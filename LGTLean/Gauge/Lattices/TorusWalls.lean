/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The least number of walls on a torus

Let the vertices of the torus `(ℤ/L)^D`, `L ≥ 2`, carry signs that are not all equal. Then at least
`2 D` links have different signs at their ends (`LGT.TorusWalls.two_mul_le_card_walls`). This is
the number for one flipped vertex.

*Proof.* Let `I` be the set of the directions in which no link has different signs at its ends. A
line in another direction with a change of the sign has at least two. The signs are invariant under
the translations in the directions of `I`, so in one of the other directions there are at least
`2 · 2^{|I|} ≥ 2 (|I| + 1)` such links, and at least two in each of the remaining ones.

The same with probabilities `a_x ∈ [0, 1]` in place of the signs: for independent random signs that
are `+` with the probabilities `a_x`, the mean number of the links with different signs is
`Σ_{(x, y)} (a_x (1 - a_y) + a_y (1 - a_x))`, and it is at least `2 D` times the probability
that the signs are not all equal. So if the `a_x` are multiples of `1/N` and not all zero or all
one, the sum is at least `2 D/N` (`LGT.TorusWalls.two_mul_div_le_sum_walls`).

For the lattice gauge theory with staggered fermions at strong coupling `N a_x` is the number of the
quarks or holes at a vertex, and the sum is the energy of the walls between the two vacua; see
`docs/conjectures/two_pattern_gap.md`.
-/

open Finset

namespace LGT

namespace TorusWalls

variable {D L : ℕ} [NeZero L]

/-- The neighbour of a vertex of the torus in the direction `i`. -/
def next (x : Fin D → ZMod L) (i : Fin D) : Fin D → ZMod L := x + Pi.single i 1

/-- The links with different signs at their ends. -/
def walls (s : (Fin D → ZMod L) → Bool) : Finset ((Fin D → ZMod L) × Fin D) :=
  univ.filter fun e ↦ s e.1 ≠ s (next e.1 e.2)

omit [NeZero L] in
/-- A function on a cycle that never changes from `false` to `true` in the direction of a step does
not change at all, if it is `false` somewhere. -/
private theorem eq_false_of_step [NeZero L] {s : (Fin D → ZMod L) → Bool} {i : Fin D}
    (h : ∀ y, s y = false → s (next y i) = false) {y : Fin D → ZMod L} (hy : s y = false)
    (t : ZMod L) : s (y + Pi.single i t) = false := by
  have key (n : ℕ) : s (y + Pi.single i (n : ZMod L)) = false := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      have h1 := h _ ih
      rwa [next, add_assoc, ← Pi.single_add, ← Nat.cast_succ] at h1
  have h1 := key t.val
  rwa [ZMod.natCast_zmod_val] at h1

/-- In a direction with a wall there are walls of both kinds. -/
private theorem exists_both {s : (Fin D → ZMod L) → Bool} {i : Fin D} {y : Fin D → ZMod L}
    (hy : s y ≠ s (next y i)) (b : Bool) : ∃ z, s z = b ∧ s (next z i) = !b := by
  by_contra! h
  -- `b` stays `b`
  have h1 : ∀ z, s z = b → s (next z i) = b := fun z hz ↦ by
    have := h z hz
    cases b <;> cases hs : s (next z i) <;> simp_all
  -- so with the signs changed, `false` stays `false`
  have h2 (z) (hz : s z = b) (t : ZMod L) : s (z + Pi.single i t) = b := by
    have h3 := eq_false_of_step (s := fun x ↦ s x ^^ b) (i := i) (y := z)
      (fun x hx ↦ by simp only [bne_eq_false_iff_eq] at hx ⊢; exact h1 x hx) (by simp [hz]) t
    simpa using h3
  by_cases hb : s y = b
  · exact hy (hb.trans (h1 y hb).symm)
  · have hb' : s (next y i) = b := by
      cases b <;> cases hs : s (next y i) <;> cases hs' : s y <;> simp_all
    refine hb ?_
    have h3 := h2 _ hb' (-1)
    rwa [next, add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero] at h3

/-- **At least `2 D` walls**, for signs on the torus that are not all equal. -/
theorem two_mul_le_card_walls (hL : 2 ≤ L) {s : (Fin D → ZMod L) → Bool}
    (hs : ∃ x y, s x ≠ s y) : 2 * D ≤ (walls s).card := by
  classical
  have : Fact (1 < L) := ⟨hL⟩
  -- the walls by their directions
  set W : Fin D → Finset (Fin D → ZMod L) := fun i ↦ univ.filter fun x ↦ s x ≠ s (next x i) with hW
  have hcard : (walls s).card = ∑ i, (W i).card := by
    rw [← card_sigma]
    refine card_bij' (fun e _ ↦ ⟨e.2, e.1⟩) (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_ ?_ <;>
      simp [walls, hW]
  set I : Finset (Fin D) := univ.filter fun i ↦ W i = ∅ with hI
  have hinv : ∀ i ∈ I, ∀ x, s (next x i) = s x := fun i hi x ↦ by
    by_contra h
    have h1 : x ∈ W i := mem_filter.2 ⟨mem_univ x, Ne.symm h⟩
    rw [(mem_filter.1 hi).2] at h1
    exact notMem_empty x h1
  -- translations in the directions of `I`
  have htrans (A : Finset (Fin D)) (hA : A ⊆ I) (x : Fin D → ZMod L) :
      s (x + ∑ i ∈ A, Pi.single i 1) = s x := by
    induction A using Finset.induction_on generalizing x with
    | empty => simp
    | insert i A hi ih =>
      rw [sum_insert hi, ← add_assoc, ih fun j hj ↦ hA (mem_insert_of_mem hj)]
      exact hinv i (hA (mem_insert_self i A)) x
  have hinj : Function.Injective fun A : Finset (Fin D) ↦
      (∑ i ∈ A, Pi.single i 1 : Fin D → ZMod L) := fun A B h ↦ by
    ext i
    have h1 := congrFun h i
    simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq] at h1
    constructor <;> intro hi <;> by_contra hi'
    · rw [ite_eq_left hi, ite_eq_right hi'] at h1
      exact one_ne_zero h1
    · rw [ite_eq_right hi', ite_eq_left hi] at h1
      exact zero_ne_one h1
  -- both kinds of walls
  have htwo : ∀ i, i ∉ I → 2 * 2 ^ I.card ≤ (W i).card := fun i hi ↦ by
    have h1 : (W i).Nonempty := ne_empty_iff_nonempty.1 fun h ↦ hi (mem_filter.2 ⟨mem_univ i, h⟩)
    obtain ⟨y, hy⟩ := h1
    have hy' := (mem_filter.1 hy).2
    choose z hz hz' using fun b ↦ exists_both hy' b
    have hsub : (univ ×ˢ I.powerset).image
        (fun p : Bool × Finset (Fin D) ↦ z p.1 + ∑ i ∈ p.2, Pi.single i 1) ⊆ W i := by
      intro x hx
      obtain ⟨⟨b, A⟩, hp, rfl⟩ := mem_image.1 hx
      have hA : A ⊆ I := mem_powerset.1 (mem_product.1 hp).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 : next (z b + ∑ i ∈ A, Pi.single i 1) i = next (z b) i + ∑ i ∈ A, Pi.single i 1 := by
        rw [next, next, add_right_comm]
      rw [h2, htrans A hA, htrans A hA, hz, hz']
      cases b <;> simp
    refine le_trans (le_of_eq ?_) (card_le_card hsub)
    rw [card_image_of_injOn, card_product, card_powerset, card_univ, Fintype.card_bool]
    rintro ⟨b, A⟩ hp ⟨b', A'⟩ hp' h
    have hA : A ⊆ I := mem_powerset.1 (mem_product.1 (mem_coe.1 hp)).2
    have hA' : A' ⊆ I := mem_powerset.1 (mem_product.1 (mem_coe.1 hp')).2
    have h3 := congrArg s h
    simp only [htrans A hA, htrans A' hA', hz] at h3
    subst h3
    exact Prod.ext rfl (hinj (add_left_cancel h))
  -- some direction is not in `I`
  have hex : ∃ i, i ∉ I := by
    by_contra! hall
    obtain ⟨x, y, hxy⟩ := hs
    refine hxy ?_
    have hstep (i : Fin D) (t : ℕ) (x : Fin D → ZMod L) :
        s (x + Pi.single i (t : ZMod L)) = s x := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.cast_succ, Pi.single_add, ← add_assoc]
        exact (hinv i (hall i) _).trans ih
    have key (A : Finset (Fin D)) (v : Fin D → ZMod L) :
        s (x + ∑ i ∈ A, Pi.single i (v i)) = s x := by
      induction A using Finset.induction_on with
      | empty => simp
      | insert i A hi ih =>
        rw [sum_insert hi, add_comm (Pi.single i _), ← add_assoc, ← ih]
        have h1 := hstep i (v i).val (x + ∑ i ∈ A, Pi.single i (v i))
        rwa [ZMod.natCast_zmod_val] at h1
    have h1 := key univ (y - x)
    rw [univ_sum_single, add_sub_cancel] at h1
    exact h1.symm
  obtain ⟨j, hj⟩ := hex
  have hpow : I.card + 1 ≤ 2 ^ I.card := Nat.lt_two_pow_self
  have h1 : (Iᶜ.erase j).card + (I.card + 1) = D := by
    have h2 := card_erase_add_one (mem_compl.2 hj)
    have h3 := card_add_card_compl I
    rw [Fintype.card_fin] at h3
    omega
  calc 2 * D = (Iᶜ.erase j).card * 2 + 2 * (I.card + 1) := by omega
    _ ≤ ∑ i ∈ Iᶜ.erase j, (W i).card + (W j).card := by
        refine add_le_add ?_ ((Nat.mul_le_mul_left 2 hpow).trans (htwo j hj))
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun i hi ↦ ?_
        have h2 := htwo i (mem_compl.1 (mem_of_mem_erase hi))
        have h3 : 1 ≤ 2 ^ I.card := Nat.one_le_two_pow
        omega
    _ = ∑ i ∈ Iᶜ, (W i).card := sum_erase_add _ _ (mem_compl.2 hj)
    _ ≤ ∑ i, (W i).card := sum_le_sum_of_subset (subset_univ _)
    _ = _ := hcard.symm

/-! ### Random signs -/

section Random

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The probability of the signs `s`, for independent signs that are `true` with the probabilities
`a x`. -/
def weight (a : X → ℝ) (s : X → Bool) : ℝ := ∏ x, if s x then a x else 1 - a x

theorem sum_weight (a : X → ℝ) : ∑ s, weight a s = 1 := by
  have h := Fintype.prod_sum fun (x : X) (b : Bool) ↦ if b then a x else 1 - a x
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_sub_cancel,
    prod_const_one] at h
  exact h.symm

omit [DecidableEq X] in
theorem weight_nonneg {a : X → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ 1) (s : X → Bool) :
    0 ≤ weight a s :=
  prod_nonneg fun x _ ↦ by
    split_ifs
    exacts [h0 x, sub_nonneg.2 (h1 x)]

/-- The mean of a product of functions of two different signs. -/
theorem sum_weight_mul (a : X → ℝ) {x y : X} (hxy : x ≠ y) (u v : Bool → ℝ) :
    ∑ s, weight a s * (u (s x) * v (s y)) =
      (a x * u true + (1 - a x) * u false) * (a y * v true + (1 - a y) * v false) := by
  set g : X → Bool → ℝ := fun z b ↦ (if b then a z else 1 - a z) *
    ((if z = x then u b else 1) * if z = y then v b else 1) with hg
  have h1 (s : X → Bool) : weight a s * (u (s x) * v (s y)) = ∏ z, g z (s z) := by
    simp only [hg, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, weight]
  have h2 (z : X) : ∑ b, g z b =
      (if z = x then a x * u true + (1 - a x) * u false else 1) *
        if z = y then a y * v true + (1 - a y) * v false else 1 := by
    simp only [hg, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    by_cases hx : z = x
    · subst hx
      simp [hxy]
    · by_cases hy : z = y
      · subst hy
        simp [hx]
      · simp [hx, hy]
  rw [sum_congr rfl fun s _ ↦ h1 s, ← Fintype.prod_sum, prod_congr rfl fun z _ ↦ h2 z]
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

/-- The probability that two signs are different. -/
theorem sum_weight_ne (a : X → ℝ) {x y : X} (hxy : x ≠ y) :
    ∑ s, weight a s * (if s x ≠ s y then 1 else 0) = a x * (1 - a y) + a y * (1 - a x) := by
  have h1 := sum_weight_mul a hxy (fun b ↦ if b then 1 else 0) fun b ↦ if b then 0 else 1
  have h2 := sum_weight_mul a hxy (fun b ↦ if b then 0 else 1) fun b ↦ if b then 1 else 0
  simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
  have h3 : ∀ s : X → Bool, weight a s * (if s x ≠ s y then 1 else 0) =
      weight a s * ((if s x then 1 else 0) * if s y then 0 else 1) +
        weight a s * ((if s x then 0 else 1) * if s y then 1 else 0) := fun s ↦ by
    cases s x <;> cases s y <;> simp
  rw [sum_congr rfl fun s _ ↦ h3 s, sum_add_distrib, h1, h2]
  ring

omit [DecidableEq X] in
/-- The probability that all signs are equal is at most `c`, if one sign has each value with a
probability at most `c`, or if two signs are certain and different. -/
theorem weight_const_add_le {a : X → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∃ x y, x ≠ y ∧ (a x = 0 ∧ a y = 1 ∨ a x ≤ c ∧ 1 - a x ≤ c)) :
    weight a (fun _ ↦ true) + weight a (fun _ ↦ false) ≤ c := by
  classical
  have key {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {x y : X} (hxy : x ≠ y) :
      ∏ z, f z ≤ f x * f y := by
    rw [← prod_pair hxy]
    exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun z _ ↦ hf0 z) fun z _ _ ↦ hf1 z
  have e1 : weight a (fun _ ↦ true) = ∏ z, a z := by simp [weight]
  have e2 : weight a (fun _ ↦ false) = ∏ z, (1 - a z) := by simp [weight]
  obtain ⟨x, y, hxy, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := hc <;>
  · have h2 := key h0 h1 hxy
    have h3 := key (f := fun z ↦ 1 - a z) (fun z ↦ sub_nonneg.2 (h1 z))
      (fun z ↦ sub_le_self _ (h0 z)) hxy
    rw [e1, e2]
    have := h0 x; have := h0 y; have := h1 x; have := h1 y
    nlinarith

end Random

/-- **The least energy of the walls for probabilities in place of signs.** Let `0 ≤ a_x ≤ 1` be
multiples of `1/N` on the torus `(ℤ/L)^D`, `L ≥ 2`, not all zero and not all one. Then
`Σ (a_x (1 - a_y) + a_y (1 - a_x)) ≥ 2 D/N`, with the sum over the links `(x, y)`. -/
theorem two_mul_div_le_sum_walls (hL : 2 ≤ L) {N : ℕ} (hN : 0 < N) {n : (Fin D → ZMod L) → ℕ}
    (hn : ∀ x, n x ≤ N) (h0 : ∃ x, n x ≠ 0) (h1 : ∃ x, n x ≠ N) :
    2 * D / (N : ℝ) ≤ ∑ e : (Fin D → ZMod L) × Fin D, ((n e.1 : ℝ) / N *
      (1 - (n (next e.1 e.2) : ℝ) / N) + (n (next e.1 e.2) : ℝ) / N * (1 - (n e.1 : ℝ) / N)) := by
  classical
  have : Fact (1 < L) := ⟨hL⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  set a : (Fin D → ZMod L) → ℝ := fun x ↦ (n x : ℝ) / N with ha
  have ha0 (x) : 0 ≤ a x := by positivity
  have ha1 (x) : a x ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hn x)
  have hne (x : Fin D → ZMod L) (i : Fin D) : x ≠ next x i := fun h ↦ by
    have h2 := congrFun h i
    simp [next] at h2
  -- the mean number of walls
  have h2 : ∑ e : (Fin D → ZMod L) × Fin D, (a e.1 * (1 - a (next e.1 e.2)) +
      a (next e.1 e.2) * (1 - a e.1)) = ∑ s, weight a s * ((walls s).card : ℝ) := by
    simp only [← sum_weight_ne a (hne _ _)]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← mul_sum, walls, card_filter]
    push_cast
    rfl
  have hct : (fun _ : Fin D → ZMod L ↦ true) ≠ fun _ ↦ false := fun h ↦
    Bool.noConfusion (congrFun h 0)
  have h3 : 2 * D * (1 - (weight a (fun _ ↦ true) + weight a fun _ ↦ false)) ≤
      ∑ s, weight a s * ((walls s).card : ℝ) := by
    have h4 : 1 - (weight a (fun _ ↦ true) + weight a fun _ ↦ false) =
        ∑ s ∈ univ \ {(fun _ ↦ true), fun _ ↦ false}, weight a s := by
      rw [← sum_weight a, ← sum_pair hct, sum_sdiff_eq_sub (subset_univ _)]
    rw [h4, mul_sum]
    refine le_trans (sum_le_sum fun s hs ↦ ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun s _ _ ↦ mul_nonneg (weight_nonneg ha0 ha1 s) (Nat.cast_nonneg _))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg ha0 ha1 s)
    have h5 : ∃ x y, s x ≠ s y := by
      by_contra! h6
      refine (mem_sdiff.1 hs).2 ?_
      have h7 : s = fun _ ↦ s 0 := funext fun x ↦ h6 x 0
      rw [h7]
      cases s 0 <;> simp
    exact_mod_cast two_mul_le_card_walls hL h5
  -- the signs are not always all equal
  have hc0 : (0 : ℝ) ≤ 1 - 1 / N :=
    sub_nonneg.2 ((div_le_one hN').2 (by exact_mod_cast hN))
  have hex : ∃ x y, x ≠ y ∧ (a x = 0 ∧ a y = 1 ∨ a x ≤ 1 - 1 / N ∧ 1 - a x ≤ 1 - 1 / N) := by
    by_cases h : ∃ x, n x ≠ 0 ∧ n x ≠ N
    · obtain ⟨x, hx0, hx1⟩ := h
      refine ⟨x, _, hne x ⟨0, hD⟩, .inr ⟨?_, ?_⟩⟩
      · have h4 : (n x : ℝ) + 1 ≤ N := by exact_mod_cast lt_of_le_of_ne (hn x) hx1
        rw [ha, le_sub_iff_add_le, ← add_div]
        exact (div_le_one hN').2 h4
      · refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ hN'.le) 1
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hx0
    · push Not at h
      obtain ⟨x, hx⟩ := h1
      obtain ⟨y, hy⟩ := h0
      have hx0 : n x = 0 := by_contra fun h4 ↦ hx (h x h4)
      refine ⟨x, y, fun hxy ↦ hy (hxy ▸ hx0), .inl ⟨?_, ?_⟩⟩
      · simp [ha, hx0]
      · simp [ha, h y hy, hN'.ne']
  have h4 := weight_const_add_le ha0 ha1 hc0 hex
  refine (le_trans ?_ h3).trans_eq h2.symm
  calc 2 * D / (N : ℝ) = 2 * D * (1 / N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end TorusWalls

end LGT

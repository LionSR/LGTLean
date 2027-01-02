/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConstraintCount
import LGTLean.Net.VariableRates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Runs of a history and the constraints on their values

Variables `e ∈ E` have values in a set `X` with `q` elements at the times `0, 1, 2, …`. The value of
`e` may change from `t` to `t + 1` only if `(e, t)` is in a finite set `c` of *cuts*. A *run* is a
maximal interval of times without a cut of `e`; it is given by `e` and its first time. A history
with the cuts `c` is a function on the runs (`LGT.RunConstraints.hist`).

Let `p ∈ P` be constraints on the values of the variables in `bd p` at one time, each of which
allows at most `κ` values of any of its variables for given values of the others. A constraint that
is satisfied at some time is a condition on the values of the runs at this time. A second kind
of condition is that a variable has the same value in a run as at the beginning of the slab of `r`
steps in which the run begins. Call a run *bound* if it is in a condition that is satisfied
(`LGT.RunConstraints.bound`).

* `LGT.RunConstraints.mem_bound_of_flat`, `LGT.RunConstraints.mem_bound_of_return`: the runs in
  satisfied conditions are bound.

The value of a run may depend on that of the run before: a history has the additional weight
`∏ K e (old value) (new value)` over the cuts (`LGT.RunConstraints.runWeight`), where the entries of
`K e ≥ 0` have the mean one in every row and are at most `k` (`LGT.RunConstraints.IsStepKernel`).
For independent values `K = 1` and `k = 1`.

* `LGT.RunConstraints.Pays`: **a family of conditions pays for its runs** if the values that satisfy
  it are at most the part `∏ ξ e` of all values, over the runs `(e, s)` in its conditions.
* `LGT.RunConstraints.pays_of_count`: this holds for `k ξ` if `κ/q ≤ ∏_{e ∈ bd p} ξ e` for every
  `p`, `κ/q ≤ (ξ e)²` and `ξ e ≤ 1`.
* `LGT.RunConstraints.pays_of_time`: it holds for `ξ ≥ ζ` if `k κ / q ≤ ζ ^ (m v + 2)`, where a
  constraint has at most `v` variables and a variable is in at most `m` constraints. **Here only the
  product `k κ / q` enters.**
* `LGT.RunConstraints.sum_bound_le`: **if the conditions pay, then for every `F ≥ 0`**

  `Σ_u weight u · F (bound u) ≤ q ^ #runs · Σ_S F S · ∏_{(e, s) ∈ S} (2 ^ (m + 1) ξ e)`,

  over all sets `S` of runs.

So a set of bound runs costs the product of the `ξ`, whatever the conditions are that bind them. The
factor `2 ^ (m + 1)` is for the choice of the conditions that begin with a run.

*Proofs.* For independent values `LGT.RunConstraints.pays_of_count` is the counting lemma
`LGT.ConstraintCount.card_sat_le`. With a kernel, the factor for the cut before a run in a condition
is at most `k`. After this no remaining factor depends on the value of the last other run, except
that for the cut before it, whose mean is one; so these runs can be summed out, beginning with the
last one (`LGT.RunConstraints.sum_edges_le`). For `LGT.RunConstraints.pays_of_time` sum over all
runs in this order. A run in conditions that have no later run has at most `κ` values, of a density
of at most `k`, and pays for all these conditions at once.
-/

open Finset Function

noncomputable section

namespace LGT.RunConstraints

/-! ### Chains of values -/

section Edges

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]

/-- The sum over one value first. -/
theorem card_mul_sum_eq (i : ι) (F : (ι → X) → ℝ) :
    (Fintype.card X : ℝ) * ∑ u, F u = ∑ u, ∑ y, F (update u i y) := by
  rw [VariableRates.sum_update i fun _ h ↦ F h]
  simp [mul_sum]

/-- **The sum over chains of values.** The value of `i ∈ J` has the density `K i` with respect to
that of `pred i`, which is of a lower rank. The values outside of `S` can be summed out. -/
theorem sum_edges_le [Nonempty X] {pred : ι → ι} {rank : ι → ℕ} {K : ι → X → X → ℝ} {k : ℝ}
    (hk : 1 ≤ k) (hK0 : ∀ i a b, 0 ≤ K i a b) (hKk : ∀ i a b, K i a b ≤ k)
    (hK : ∀ i a, ∑ b, K i a b = Fintype.card X) {S : Finset ι} {F : (ι → X) → ℝ}
    (hF : ∀ u, 0 ≤ F u) (hS : ∀ u u', (∀ i ∈ S, u i = u' i) → F u = F u') (n : ℕ) :
    ∀ J : Finset ι, #J = n → (∀ i ∈ J, rank (pred i) < rank i) →
      ∑ u, (∏ i ∈ J, K i (u (pred i)) (u i)) * F u ≤ k ^ #(J ∩ S) * ∑ u, F u := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hq : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero => intro J hJ _; simp [card_eq_zero.1 hJ]
  | succ n ih =>
    intro J hJ hr
    have hprod : ∀ (J : Finset ι) (u : ι → X), 0 ≤ ∏ i ∈ J, K i (u (pred i)) (u i) :=
      fun J u ↦ prod_nonneg fun i _ ↦ hK0 _ _ _
    by_cases h : ∃ i ∈ J, i ∈ S
    · obtain ⟨i, hiJ, hiS⟩ := h
      have h1 := ih (J.erase i) (by rw [card_erase_of_mem hiJ, hJ]; rfl) fun j hj ↦
        hr j (mem_of_mem_erase hj)
      have h2 : #(J ∩ S) = #(J.erase i ∩ S) + 1 := by
        rw [erase_inter, card_erase_of_mem (mem_inter.2 ⟨hiJ, hiS⟩),
          Nat.sub_add_cancel (card_pos.2 ⟨i, mem_inter.2 ⟨hiJ, hiS⟩⟩)]
      rw [h2, pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hk0)
      rw [mul_sum]
      refine sum_le_sum fun u _ ↦ ?_
      rw [← mul_prod_erase J _ hiJ, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hKk _ _ _) (mul_nonneg (hprod _ _) (hF u))
    · push Not at h
      obtain ⟨i, hiJ, hmax⟩ := exists_max_image J rank (card_pos.1 (by omega))
      have h1 := ih (J.erase i) (by rw [card_erase_of_mem hiJ, hJ]; rfl) fun j hj ↦
        hr j (mem_of_mem_erase hj)
      have h2 : J ∩ S = J.erase i ∩ S := by
        rw [erase_inter, erase_eq_of_notMem fun h3 ↦ h i hiJ (mem_inter.1 h3).2]
      rw [h2]
      refine le_trans (le_of_eq ?_) h1
      refine mul_left_cancel₀ hq.ne' ?_
      rw [card_mul_sum_eq i, mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      have h3 : pred i ≠ i := fun h3 ↦ by have := hr i hiJ; rw [h3] at this; exact this.ne rfl
      have h4 : ∀ y, ∏ j ∈ J.erase i, K j (update u i y (pred j)) (update u i y j) =
          ∏ j ∈ J.erase i, K j (u (pred j)) (u j) := fun y ↦ prod_congr rfl fun j hj ↦ by
        obtain ⟨h5, h6⟩ := mem_erase.1 hj
        have h7 : pred j ≠ i := fun h7 ↦ by
          have h8 := hr j h6
          rw [h7] at h8
          exact (h8.trans_le (hmax j h6)).ne rfl
        rw [update_of_ne h5, update_of_ne h7]
      have h5 : ∀ y, F (update u i y) = F u := fun y ↦ hS _ _ fun j hj ↦
        update_of_ne (fun h6 ↦ h i hiJ (by rwa [← h6])) _ _
      simp only [← mul_prod_erase J _ hiJ, h4, h5, update_self, update_of_ne h3, mul_assoc]
      rw [← sum_mul, hK]

/-- The sum over the value of one variable. -/
theorem sum_le_of_update [Nonempty X] (i : ι) {F P H I : (ι → X) → ℝ} {c : ℝ}
    (hF : ∀ u y, F (update u i y) = P u * H (update u i y)) (hP : ∀ u, 0 ≤ P u)
    (hc : ∀ u, ∑ y, H (update u i y) ≤ c * I u) :
    ∑ u, F u ≤ c / Fintype.card X * ∑ u, P u * I u := by
  have hq : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  rw [div_mul_eq_mul_div, le_div_iff₀' hq, card_mul_sum_eq i, mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  simp only [hF, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hc u) (hP u)).trans_eq (by ring)

omit [Fintype ι] [DecidableEq ι] [Fintype X] in
open scoped Classical in
/-- All conditions of a family hold only if one of them and those of a part hold. -/
theorem ite_forall_le {C : Type*} {𝒞 𝒞' : Finset C} (h : 𝒞' ⊆ 𝒞) {c₀ : C} (hc₀ : c₀ ∈ 𝒞)
    (s : C → Prop) : (if ∀ c ∈ 𝒞, s c then (1 : ℝ) else 0) ≤
      (if ∀ c ∈ 𝒞', s c then 1 else 0) * if s c₀ then 1 else 0 := by
  by_cases h7 : ∀ c ∈ 𝒞, s c
  · rw [ite_eq_left h7, ite_eq_left fun c hc ↦ h7 c (h hc), ite_eq_left (h7 c₀ hc₀), mul_one]
  · rw [ite_eq_right h7]
    split_ifs <;> norm_num

omit [Fintype ι] in
/-- The product over the variables of two parts of a family of conditions. -/
theorem prod_biUnion_filter_le {C : Type*} {bd : C → Finset ι} {ξ : ι → ℝ} (h0 : ∀ i, 0 ≤ ξ i)
    (h1 : ∀ i, ξ i ≤ 1) (𝒞 : Finset C) (p : C → Prop)
    [DecidablePred p] :
    (∏ x ∈ (𝒞.filter p).biUnion bd, ξ x) * ∏ x ∈ (𝒞.filter fun c ↦ ¬ p c).biUnion bd, ξ x ≤
      ∏ x ∈ 𝒞.biUnion bd, ξ x := by
  classical
  have h8 : 𝒞.biUnion bd =
      (𝒞.filter p).biUnion bd ∪ (𝒞.filter fun c ↦ ¬ p c).biUnion bd := by
    rw [← union_biUnion, filter_union_filter_not_eq]
  rw [h8, ← prod_union_inter]
  exact mul_le_of_le_one_right (prod_nonneg fun x _ ↦ h0 x)
    (prod_le_one₀ (fun x _ ↦ h0 x) fun x _ ↦ h1 x)

omit [Fintype ι] [DecidableEq ι] in
/-- The sum over the value of a variable in a condition that allows at most `κ` values. -/
theorem sum_mul_le_of_card {A J : X → ℝ} {k w : ℝ} {κ : ℕ} {p : X → Prop} [DecidablePred p]
    (hk : 0 ≤ k) (hw : 0 ≤ w) (hA : ∀ y, A y ≤ k) (hJ0 : ∀ y, 0 ≤ J y)
    (hJ : ∀ y, J y ≤ w * if p y then 1 else 0) (hp : #(univ.filter p) ≤ κ) :
    ∑ y, A y * J y ≤ k * κ * w := by
  refine (sum_le_sum fun y _ ↦ mul_le_mul (hA y) (hJ y) (hJ0 y) hk).trans ?_
  rw [← mul_sum, ← mul_sum, sum_boole]
  have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hp) (mul_nonneg hk hw)
  linarith

open scoped Classical in
/-- **Chains of values that satisfy conditions.** The sum goes over the values one after the other,
beginning with the last one. If this value is in a condition of the family `𝒞`, it has at most `κ`
values, each of the density at most `k`, and all conditions with it are paid for at once. So the
product `k κ` enters, and not a power of `k`. -/
theorem sum_edges_sat_le [Nonempty X] {C : Type*} {bd : C → Finset ι}
    {sat : C → (ι → X) → Prop} {κ : ℕ} (H : ConstraintCount.Determines bd sat κ) {pred : ι → ι}
    {rank : ι → ℕ} {K : ι → X → X → ℝ} {k : ℝ} (hk : 1 ≤ k) (hK0 : ∀ i a b, 0 ≤ K i a b)
    (hKk : ∀ i a b, K i a b ≤ k) (hK : ∀ i a, ∑ b, K i a b = Fintype.card X) {ξ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ ξ i) (h1 : ∀ i, ξ i ≤ 1) {𝒞₀ : Finset C}
    (hpay : ∀ i, ∀ 𝒟 ⊆ 𝒞₀, 𝒟.Nonempty → (∀ c ∈ 𝒟, i ∈ bd c ∧ ∀ x ∈ bd c, rank x ≤ rank i) →
      k * κ / Fintype.card X ≤ ∏ x ∈ 𝒟.biUnion bd, ξ x) (n : ℕ) :
    ∀ (R J : Finset ι) (𝒞 : Finset C), #R = n → J ⊆ R → 𝒞 ⊆ 𝒞₀ → 𝒞.biUnion bd ⊆ R →
      (∀ i ∈ J, rank (pred i) < rank i) →
      ∑ u : ι → X, (∏ i ∈ J, K i (u (pred i)) (u i)) * (if ∀ c ∈ 𝒞, sat c u then 1 else 0) ≤
        (Fintype.card X : ℝ) ^ Fintype.card ι * ∏ x ∈ 𝒞.biUnion bd, ξ x := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hq : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero =>
    intro R J 𝒞 hR hJ _ h𝒞 _
    rw [card_eq_zero.1 hR, subset_empty] at hJ h𝒞
    rw [hJ, h𝒞]
    simp only [prod_empty, one_mul, mul_one]
    refine (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun u _ ↦ by split_ifs <;> norm_num).trans ?_
    simp
  | succ n ih =>
    intro R J 𝒞 hR hJR h𝒞₀ h𝒞 hr
    obtain ⟨i, hiR, hmax⟩ := exists_max_image R rank (card_pos.1 (by omega))
    have hJ' : J.erase i ⊆ R.erase i := erase_subset_erase i hJR
    have hr' : ∀ j ∈ J.erase i, rank (pred j) < rank j := fun j hj ↦ hr j (mem_of_mem_erase hj)
    set 𝒟 := 𝒞.filter fun c ↦ i ∈ bd c with h𝒟
    set 𝒞' := 𝒞.filter fun c ↦ i ∉ bd c with h𝒞'
    have hsub : 𝒞'.biUnion bd ⊆ R.erase i := fun x hx ↦ by
      obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
      obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
      exact mem_erase.2 ⟨fun h ↦ hc2 (by rwa [h] at hxc), h𝒞 (mem_biUnion.2 ⟨c, hc1, hxc⟩)⟩
    have key := ih (R.erase i) (J.erase i) 𝒞' (by rw [card_erase_of_mem hiR, hR]; rfl) hJ'
      ((filter_subset _ _).trans h𝒞₀) hsub hr'
    -- the factors that do not depend on the value of `i`
    have h4 : ∀ (u : ι → X) y, ∏ j ∈ J.erase i, K j (update u i y (pred j)) (update u i y j) =
        ∏ j ∈ J.erase i, K j (u (pred j)) (u j) := fun u y ↦ prod_congr rfl fun j hj ↦ by
      obtain ⟨h5, h6⟩ := mem_erase.1 hj
      have h7 : pred j ≠ i := fun h7 ↦ by
        have h8 := hr j h6
        rw [h7] at h8
        exact (h8.trans_le (hmax j (hJR h6))).ne rfl
      rw [update_of_ne h5, update_of_ne h7]
    have h5 : ∀ (u : ι → X) y c, i ∉ bd c → (sat c (update u i y) ↔ sat c u) := fun u y c hc ↦ by
      have h6 : ∀ x ∈ bd c, update u i y x = u x := fun x hx ↦
        update_of_ne (fun h ↦ hc (by rwa [h] at hx)) _ _
      exact ⟨H.congr c _ _ h6, H.congr c _ _ fun x hx ↦ (h6 x hx).symm⟩
    set I : Finset C → (ι → X) → ℝ := fun 𝒜 u ↦ if ∀ c ∈ 𝒜, sat c u then 1 else 0 with hI
    have hI0 : ∀ 𝒜 u, 0 ≤ I 𝒜 u := fun 𝒜 u ↦ by simp only [hI]; split_ifs <;> norm_num
    have hI' : ∀ u y, I 𝒞' (update u i y) = I 𝒞' u := fun u y ↦ if_congr
      (forall₂_congr fun c hc ↦ h5 u y c (mem_filter.1 hc).2) rfl rfl
    set g : (ι → X) → ℝ := fun u ↦ if i ∈ J then K i (u (pred i)) (u i) else 1 with hg
    have hsplit : ∀ u : ι → X, ∏ j ∈ J, K j (u (pred j)) (u j) =
        g u * ∏ j ∈ J.erase i, K j (u (pred j)) (u j) := fun u ↦ by
      by_cases hi : i ∈ J
      · rw [hg, ← mul_prod_erase J _ hi]; simp only [hi, ite_true]
      · rw [hg, erase_eq_of_notMem hi]; simp only [hi, ite_false, one_mul]
    have hP : ∀ u : ι → X, 0 ≤ ∏ j ∈ J.erase i, K j (u (pred j)) (u j) := fun u ↦
      prod_nonneg fun _ _ ↦ hK0 _ _ _
    -- the sum over the value of `i`
    have hone : ∀ (c : ℝ), (∀ u, ∑ y, g (update u i y) * I 𝒞 (update u i y) ≤ c * I 𝒞' u) →
        ∑ u : ι → X, (∏ j ∈ J, K j (u (pred j)) (u j)) * I 𝒞 u ≤ c / Fintype.card X *
          ∑ u : ι → X, (∏ j ∈ J.erase i, K j (u (pred j)) (u j)) * I 𝒞' u := fun c hc ↦
      sum_le_of_update i (H := fun u ↦ g u * I 𝒞 u) (fun u y ↦ by rw [hsplit, h4]; ring) hP hc
    have hpi : i ∈ J → pred i ≠ i := fun hi h ↦ by
      have := hr i hi; rw [h] at this; exact this.ne rfl
    rcases 𝒟.eq_empty_or_nonempty with hD | hD
    · -- no condition
      have hCC : 𝒞' = 𝒞 := filter_eq_self.2 fun c hc hi ↦
        notMem_empty c (hD ▸ mem_filter.2 ⟨hc, hi⟩)
      refine (hone (Fintype.card X) fun u ↦ ?_).trans ?_
      · rw [← hCC]
        simp only [hI', ← sum_mul]
        refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (hI0 _ _)
        by_cases hi : i ∈ J
        · simp only [hg, hi, ite_true, update_self, update_of_ne (hpi hi), hK]
        · simp only [hg, hi, ite_false, sum_const, card_univ, nsmul_eq_mul, mul_one]
      · rw [div_self hq.ne', one_mul]
        rw [hCC] at key ⊢; exact key
    · -- the conditions with the value of `i`
      obtain ⟨c₀, hc₀⟩ := hD
      obtain ⟨hc1, hc2⟩ := mem_filter.1 hc₀
      refine (hone (k * κ) fun u ↦ ?_).trans ?_
      · refine sum_mul_le_of_card hk0 (hI0 _ _) (fun y ↦ ?_) (fun y ↦ hI0 _ _) (fun y ↦ ?_)
          (by convert H.card_le c₀ i hc2 u)
        · simp only [hg]; split_ifs; exacts [hKk _ _ _, hk]
        · rw [← hI' u y]
          exact ite_forall_le (filter_subset _ _) hc1 fun c ↦ sat c (update u i y)
      · have h6 := hpay i 𝒟 ((filter_subset _ _).trans h𝒞₀) ⟨c₀, hc₀⟩ fun c hc ↦
          ⟨(mem_filter.1 hc).2, fun x hx ↦
            hmax x (h𝒞 (mem_biUnion.2 ⟨c, (mem_filter.1 hc).1, hx⟩))⟩
        have hnn : ∀ s : Finset ι, 0 ≤ ∏ x ∈ s, ξ x := fun s ↦ prod_nonneg fun x _ ↦ h0 x
        have h7 : (∏ x ∈ 𝒟.biUnion bd, ξ x) * ∏ x ∈ 𝒞'.biUnion bd, ξ x ≤
            ∏ x ∈ 𝒞.biUnion bd, ξ x := prod_biUnion_filter_le h0 h1 𝒞 (i ∈ bd ·)
        calc _ ≤ (∏ x ∈ 𝒟.biUnion bd, ξ x) * ((Fintype.card X : ℝ) ^ Fintype.card ι *
              ∏ x ∈ 𝒞'.biUnion bd, ξ x) := mul_le_mul h6 key (sum_nonneg fun u _ ↦
                mul_nonneg (hP u) (hI0 _ _)) (hnn _)
          _ = (Fintype.card X : ℝ) ^ Fintype.card ι * ((∏ x ∈ 𝒟.biUnion bd, ξ x) *
              ∏ x ∈ 𝒞'.biUnion bd, ξ x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)

end Edges

variable {E X P : Type*}

/-! ### Runs -/

open scoped Classical in
/-- The first time of the run of `e` that contains the time `t`. -/
def first (c : Finset (E × ℕ)) (e : E) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if (e, t) ∈ c then t + 1 else first c e t

variable {c : Finset (E × ℕ)} {e f : E} {s t : ℕ}

theorem first_succ_of_mem (h : (e, t) ∈ c) : first c e (t + 1) = t + 1 := ite_eq_left h

theorem first_succ_of_notMem (h : (e, t) ∉ c) : first c e (t + 1) = first c e t := ite_eq_right h

theorem first_le (c : Finset (E × ℕ)) (e : E) (t : ℕ) : first c e t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    by_cases h : (e, t) ∈ c
    · rw [first_succ_of_mem h]
    · rw [first_succ_of_notMem h]
      exact ih.trans t.le_succ

/-- The run does not change between its first time and `t`. -/
theorem first_eq_of_le (h1 : first c e t ≤ s) (h2 : s ≤ t) : first c e s = first c e t := by
  induction t with
  | zero => rw [Nat.le_zero.1 h2]
  | succ t ih =>
    rcases h2.eq_or_lt with rfl | h2
    · rfl
    by_cases h : (e, t) ∈ c
    · rw [first_succ_of_mem h] at h1
      omega
    · rw [first_succ_of_notMem h] at h1 ⊢
      exact ih h1 (Nat.lt_succ_iff.1 h2)

theorem first_first (c : Finset (E × ℕ)) (e : E) (t : ℕ) : first c e (first c e t) = first c e t :=
  first_eq_of_le le_rfl (first_le c e t)

variable [Fintype E] [DecidableEq E]

/-- The beginnings of the runs: the time zero, and the times after a cut. -/
def starts (c : Finset (E × ℕ)) : Finset (E × ℕ) :=
  univ.map ⟨fun e ↦ (e, 0), fun _ _ h ↦ (Prod.ext_iff.1 h).1⟩ ∪
    c.map ⟨fun y ↦ (y.1, y.2 + 1), fun y y' h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext h1 (Nat.succ_injective h2)⟩

theorem mem_starts {x : E × ℕ} : x ∈ starts c ↔ x.2 = 0 ∨ ∃ t, x.2 = t + 1 ∧ (x.1, t) ∈ c := by
  simp only [starts, mem_union, mem_map, mem_univ, true_and]
  refine or_congr ⟨?_, fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩⟩ ⟨?_, ?_⟩
  · rintro ⟨e, rfl⟩
    rfl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, rfl, hy⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨_, h2, Prod.ext rfl h1.symm⟩

theorem card_starts (c : Finset (E × ℕ)) : #(starts c) = Fintype.card E + #c := by
  rw [starts, card_union_of_disjoint, card_map, card_map, card_univ]
  refine disjoint_left.2 fun x h1 h2 ↦ ?_
  obtain ⟨e, -, rfl⟩ := mem_map.1 h1
  obtain ⟨y, -, h3⟩ := mem_map.1 h2
  exact absurd (Prod.ext_iff.1 h3).2 (Nat.succ_ne_zero _)

theorem first_mem (c : Finset (E × ℕ)) (e : E) (t : ℕ) : (e, first c e t) ∈ starts c := by
  induction t with
  | zero => exact mem_starts.2 (.inl rfl)
  | succ t ih =>
    by_cases h : (e, t) ∈ c
    · rw [first_succ_of_mem h]
      exact mem_starts.2 (.inr ⟨t, rfl, h⟩)
    · rwa [first_succ_of_notMem h]

theorem first_eq_self {x : E × ℕ} (h : x ∈ starts c) : first c x.1 x.2 = x.2 := by
  obtain ⟨e, s⟩ := x
  rcases mem_starts.1 h with h | ⟨t, h, h1⟩
  · dsimp only at h ⊢
    rw [h]
    rfl
  · dsimp only at h ⊢
    rw [h, first_succ_of_mem h1]

/-- The runs of the histories with the cuts `c`. -/
abbrev Run (c : Finset (E × ℕ)) : Type _ := {x : E × ℕ // x ∈ starts c}

/-- The run of `e` at the time `t`. -/
def run (c : Finset (E × ℕ)) (e : E) (t : ℕ) : Run c := ⟨(e, first c e t), first_mem c e t⟩

theorem run_eq_iff : run c e s = run c f t ↔ e = f ∧ first c e s = first c f t := by
  rw [Subtype.ext_iff, Prod.ext_iff]
  rfl

theorem run_self (x : Run c) : run c x.val.1 x.val.2 = x :=
  Subtype.ext (Prod.ext rfl (first_eq_self x.property))

theorem run_succ_of_notMem (h : (e, t) ∉ c) : run c e (t + 1) = run c e t :=
  run_eq_iff.2 ⟨rfl, first_succ_of_notMem h⟩

/-- **The history** with given values of the runs. -/
def hist (u : Run c → X) (t : ℕ) (e : E) : X := u (run c e t)

/-- Every history with the cuts `c` is given by the values of its runs. -/
theorem hist_eq {g : ℕ → E → X} (h : ∀ e t, (e, t) ∉ c → g (t + 1) e = g t e) :
    hist (fun x : Run c ↦ g x.val.2 x.val.1) = g := by
  funext t e
  change g (first c e t) e = g t e
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h1 : (e, t) ∈ c
    · rw [first_succ_of_mem h1]
    · rw [first_succ_of_notMem h1, ih, h e t h1]

/-! ### Conditions on the values of the runs -/

variable (bd : P → Finset E) (flat : P → (E → X) → Prop) (r : ℕ)

/-- The conditions: a constraint at the first time of a run, and the return of a variable to its
value at the beginning of the slab. -/
abbrev Cond (P : Type*) (c : Finset (E × ℕ)) : Type _ := (Run c × P) ⊕ Run c

/-- The beginning of the slab in which a run begins. -/
def slabOf (r s : ℕ) : ℕ := r * ((s - 1) / r)

theorem slabOf_lt (hs : s ≠ 0) : slabOf r s < s :=
  (Nat.mul_div_le _ _).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hs) one_pos)

/-- The runs in a condition. -/
def condRuns : Cond P c → Finset (Run c)
  | .inl (x, p) => (bd p).image fun e ↦ run c e x.val.2
  | .inr x => if x.val.2 = 0 then ∅ else {run c x.val.1 (slabOf r x.val.2), x}

/-- A condition is satisfied. -/
def Holds : Cond P c → (Run c → X) → Prop
  | .inl (x, p), u => flat p (hist u x.val.2)
  | .inr x, u => x.val.2 = 0 ∨ u (run c x.val.1 (slabOf r x.val.2)) = u x

variable {bd flat r}

open scoped Classical in
theorem determines [Fintype X] (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    {κ : ℕ} (hκ : 1 ≤ κ)
    (hcard : ∀ p, ∀ e ∈ bd p, ∀ g, #(univ.filter fun x ↦ flat p (update g e x)) ≤ κ) :
    ConstraintCount.Determines (condRuns (c := c) bd r) (Holds flat r) κ where
  congr k u u' h hk := by
    rcases k with ⟨x, p⟩ | x
    · exact hflat p _ _ (fun e he ↦ h _ (mem_image_of_mem _ he)) hk
    · rcases hk with hk | hk
      · exact .inl hk
      · by_cases h0 : x.val.2 = 0
        · exact .inl h0
        · simp only [condRuns, h0, ite_false, mem_insert, mem_singleton, forall_eq_or_imp,
            forall_eq] at h
          exact .inr (h.1 ▸ h.2 ▸ hk)
  card_le k z hz u := by
    rcases k with ⟨x, p⟩ | x
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hz
      have h1 : ∀ y, hist (update u (run c e x.val.2) y) x.val.2 = update (hist u x.val.2) e y :=
        fun y ↦ funext fun f ↦ by
          by_cases hf : f = e
          · subst hf
            simp [hist]
          · have h2 : run c f x.val.2 ≠ run c e x.val.2 := fun h ↦ hf (run_eq_iff.1 h).1
            simp [hist, hf, h2]
      simp only [Holds, h1]
      exact hcard p e he _
    · refine le_trans (card_le_one.2 fun y hy y' hy' ↦ ?_) hκ
      have hy := (mem_filter.1 hy).2
      have hy' := (mem_filter.1 hy').2
      by_cases h0 : x.val.2 = 0
      · simp [condRuns, h0] at hz
      have h2 : run c x.val.1 (slabOf r x.val.2) ≠ x := fun h ↦ by
        have h3 := (first_le c x.val.1 (slabOf r x.val.2)).trans_lt (slabOf_lt r h0)
        exact h3.ne (Prod.ext_iff.1 (Subtype.ext_iff.1 h)).2
      simp only [condRuns, h0, ite_false, mem_insert, mem_singleton] at hz
      simp only [Holds, h0, false_or] at hy hy'
      rcases hz with rfl | rfl
      · rw [update_self, update_of_ne h2.symm] at hy hy'
        rw [hy, hy']
      · rw [update_self, update_of_ne h2] at hy hy'
        rw [← hy, ← hy']

variable [Fintype P]

open scoped Classical in
/-- The conditions that begin with a run. -/
def conds (bd : P → Finset E) (c : Finset (E × ℕ)) : Finset (Cond P c) :=
  univ.filter fun k ↦ match k with
    | .inl (x, p) => x.val.1 ∈ bd p
    | .inr x => x.val.2 ≠ 0

variable (bd flat r) in
open scoped Classical in
/-- **The bound runs**: those in a condition that is satisfied. -/
def bound (u : Run c → X) : Finset (Run c) :=
  ((conds bd c).filter fun k ↦ Holds flat r k u).biUnion (condRuns bd r)

/-- The runs in a constraint that is satisfied at some time are bound. -/
theorem mem_bound_of_flat (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    (u : Run c → X) {p : P} (h : flat p (hist u t)) (he : e ∈ bd p) :
    run c e t ∈ bound bd flat r u := by
  classical
  obtain ⟨f, hf, hmax⟩ := exists_max_image (bd p) (fun f ↦ first c f t) ⟨e, he⟩
  have h1 : ∀ e ∈ bd p, run c e (first c f t) = run c e t := fun e he ↦
    run_eq_iff.2 ⟨rfl, first_eq_of_le (hmax e he) (first_le c f t)⟩
  refine mem_biUnion.2 ⟨.inl (run c f t, p), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hf⟩, ?_⟩,
    mem_image.2 ⟨e, he, h1 e he⟩⟩
  exact hflat p _ _ (fun e he ↦ congrArg u (h1 e he).symm) h

/-- The run that begins after a cut in a slab is bound if its value is that at the beginning of the
slab. -/
theorem mem_bound_of_return (u : Run c → X) (hk : (e, t) ∈ c)
    (h : hist u (t + 1) e = hist u (r * (t / r)) e) : run c e (t + 1) ∈ bound bd flat r u := by
  classical
  have h1 : (run c e (t + 1)).val.2 = t + 1 := first_succ_of_mem hk
  have h2 : slabOf r (run c e (t + 1)).val.2 = r * (t / r) := by rw [h1]; rfl
  have h3 : (run c e (t + 1)).val.1 = e := rfl
  refine mem_biUnion.2 ⟨.inr (run c e (t + 1)), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩,
    .inr ?_⟩, ?_⟩
  · change (run c e (t + 1)).val.2 ≠ 0
    rw [h1]
    exact t.succ_ne_zero
  · rw [h2, h3]
    exact h.symm
  · simp [condRuns, h1]

/-! ### The sum over the values -/

theorem card_conds_le {m : ℕ} (hm : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ m)
    (S : Finset (Run c)) :
    #((conds bd c).filter fun k ↦ condRuns bd r k ⊆ S) ≤ (m + 1) * #S := by
  classical
  have h1 : (conds bd c).filter (fun k ↦ condRuns bd r k ⊆ S) ⊆
      (S.sigma fun x ↦ univ.filter fun p ↦ x.val.1 ∈ bd p).image (fun y ↦ .inl (y.1, y.2)) ∪
        S.image .inr := fun k hk ↦ by
    obtain ⟨h2, h3⟩ := mem_filter.1 hk
    have h4 := (mem_filter.1 h2).2
    rcases k with ⟨x, p⟩ | x
    · have h5 : x ∈ S := h3 (mem_image.2 ⟨x.val.1, h4, run_self x⟩)
      exact mem_union_left _ (mem_image.2 ⟨⟨x, p⟩, mem_sigma.2
        ⟨h5, mem_filter.2 ⟨mem_univ _, h4⟩⟩, rfl⟩)
    · have h4 : x.val.2 ≠ 0 := h4
      have h5 : x ∈ S := h3 (by simp [condRuns, h4])
      exact mem_union_right _ (mem_image_of_mem _ h5)
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  rw [add_mul, one_mul]
  refine add_le_add (card_image_le.trans ?_) card_image_le
  rw [card_sigma, mul_comm]
  exact (sum_le_sum fun x _ ↦ hm x.val.1).trans_eq (by rw [sum_const, smul_eq_mul])

section Weight

variable {K : E → X → X → ℝ} {k : ℝ}

/-- **The weight of the values of the runs**, from the factors at the cuts. -/
def runWeight (K : E → X → X → ℝ) (c : Finset (E × ℕ)) (u : Run c → X) : ℝ :=
  ∏ y ∈ c, K y.1 (hist u y.2 y.1) (hist u (y.2 + 1) y.1)

theorem runWeight_nonneg (hK : ∀ e a b, 0 ≤ K e a b) (u : Run c → X) : 0 ≤ runWeight K c u :=
  prod_nonneg fun _ _ ↦ hK _ _ _

/-- **The kernel of the new values**: it is symmetric, every row has the mean one, and the entries
are at most `k`. -/
structure IsStepKernel [Fintype X] (K : E → X → X → ℝ) (k : ℝ) : Prop where
  one_le : 1 ≤ k
  nonneg : ∀ e a b, 0 ≤ K e a b
  symm : ∀ e a b, K e a b = K e b a
  le : ∀ e a b, K e a b ≤ k
  sum_eq : ∀ e a, ∑ b, K e a b = Fintype.card X

omit [Fintype E] [DecidableEq E] in
/-- Independent new values. -/
theorem isStepKernel_one [Fintype X] : IsStepKernel (fun (_ : E) (_ _ : X) ↦ 1) 1 :=
  ⟨le_rfl, fun _ _ _ ↦ zero_le_one, fun _ _ _ ↦ rfl, fun _ _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩

theorem runWeight_one (u : Run c → X) : runWeight (fun _ _ _ ↦ 1) c u = 1 :=
  prod_const_one

open scoped Classical in
/-- The weight as a product over the runs that begin after a cut. -/
theorem prod_cuts_eq_runWeight (u : Run c → X) : ∏ x ∈ c.image fun y ↦ run c y.1 (y.2 + 1),
    K x.val.1 (u (run c x.val.1 (x.val.2 - 1))) (u x) = runWeight K c u := by
  have hval : ∀ y ∈ c, (run c y.1 (y.2 + 1)).val = (y.1, y.2 + 1) := fun y hy ↦
    Prod.ext rfl (first_succ_of_mem hy)
  have hinj : Set.InjOn (fun y : E × ℕ ↦ run c y.1 (y.2 + 1)) c := fun y hy y' hy' h ↦ by
    have h1 := congrArg Subtype.val h
    simp only [hval y hy, hval y' hy', Prod.mk.injEq, Nat.succ_inj] at h1
    exact Prod.ext h1.1 h1.2
  rw [prod_image hinj]
  refine prod_congr rfl fun y hy ↦ ?_
  simp only [hval y hy, Nat.add_sub_cancel]
  rfl

variable [Fintype X] [Nonempty X]

/-- **The runs outside of `S` can be summed out.** -/
theorem sum_runWeight_le (hK : IsStepKernel K k) {S : Finset (Run c)} {F : (Run c → X) → ℝ}
    (hF : ∀ u, 0 ≤ F u) (hS : ∀ u u', (∀ x ∈ S, u x = u' x) → F u = F u') :
    ∑ u, runWeight K c u * F u ≤ k ^ #S * ∑ u, F u := by
  classical
  have hval : ∀ y ∈ c, (run c y.1 (y.2 + 1)).val = (y.1, y.2 + 1) := fun y hy ↦
    Prod.ext rfl (first_succ_of_mem hy)
  have h1 := sum_edges_le (ι := Run c) (pred := fun x ↦ run c x.val.1 (x.val.2 - 1))
    (rank := fun x ↦ x.val.2) (K := fun x ↦ K x.val.1) hK.one_le (fun _ ↦ hK.nonneg _)
    (fun _ ↦ hK.le _) (fun _ ↦ hK.sum_eq _) hF hS _ (c.image fun y ↦ run c y.1 (y.2 + 1)) rfl
    fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      rw [hval y hy]
      exact Nat.lt_succ_of_le (first_le c y.1 y.2)
  simp only [prod_cuts_eq_runWeight] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun u _ ↦ hF u))
  exact pow_le_pow_right₀ hK.one_le (card_le_card inter_subset_right)

end Weight

/-! ### What a family of conditions pays -/

section Pays

variable [Fintype X]

variable (K : E → X → X → ℝ) (bd flat r) (ξ : E → ℝ) in
open scoped Classical in
/-- **The conditions pay for their runs**: the values of the runs that satisfy the conditions of a
family are at most the part `∏ ξ e` of all values, with a factor `ξ e` for every run in one of the
conditions, and with the weight of the kernel. -/
def Pays : Prop :=
  ∀ c : Finset (E × ℕ), ∀ 𝒞 ⊆ conds (P := P) bd c,
    ∑ u : Run c → X, runWeight K c u * (if ∀ j ∈ 𝒞, Holds flat r j u then 1 else 0) ≤
      (Fintype.card X : ℝ) ^ (Fintype.card E + #c) *
        ∏ x ∈ 𝒞.biUnion (condRuns bd r), ξ x.val.1

variable [DecidableEq X] [Nonempty X] {K : E → X → X → ℝ} {k : ℝ} {ξ : E → ℝ} {κ : ℕ}

theorem card_run (c : Finset (E × ℕ)) : Fintype.card (Run c) = Fintype.card E + #c := by
  rw [Fintype.card_coe, card_starts]

open scoped Classical in
/-- **The payment by independent values**, with a factor `k` for every run. The conditions are
counted in an order that is not that of the time. -/
theorem pays_of_count (hK : IsStepKernel K k)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g') (hκ : 1 ≤ κ)
    (hval : ∀ p, ∀ e ∈ bd p, ∀ g, #(univ.filter fun x ↦ flat p (update g e x)) ≤ κ)
    (h0 : ∀ e, 0 ≤ ξ e) (h1 : ∀ e, ξ e ≤ 1)
    (hξ : ∀ p, κ / (Fintype.card X : ℝ) ≤ ∏ e ∈ bd p, ξ e)
    (hξ2 : ∀ e, κ / (Fintype.card X : ℝ) ≤ ξ e ^ 2) : Pays bd flat r K fun e ↦ k * ξ e := by
  intro c 𝒞 h𝒞
  have hk0 : 0 ≤ k := zero_le_one.trans hK.one_le
  set q : ℝ := (Fintype.card X : ℝ) with hq
  have hpay : ∀ k ∈ conds bd c, κ / q ≤ ∏ x ∈ condRuns bd r k, ξ x.val.1 := fun k hk ↦ by
    have hk := (mem_filter.1 hk).2
    rcases k with ⟨x, p⟩ | x
    · rw [condRuns, prod_image fun e _ f _ h ↦ (run_eq_iff.1 h).1]
      exact hξ p
    · have h3 : x.val.2 ≠ 0 := hk
      rw [condRuns, ite_eq_right h3]
      refine (hξ2 x.val.1).trans ?_
      by_cases h4 : run c x.val.1 (slabOf r x.val.2) = x
      · rw [h4, pair_eq_singleton, prod_singleton, sq]
        exact mul_le_of_le_one_left (h0 _) (h1 _)
      · rw [prod_pair h4, sq]
        rfl
  have hdet := determines (c := c) (r := r) (bd := bd) hflat hκ hval
  set T := 𝒞.biUnion (condRuns bd r) with hT
  set I : (Run c → X) → ℝ := fun u ↦ if ∀ j ∈ 𝒞, Holds flat r j u then 1 else 0 with hI
  have hI0 : ∀ u, 0 ≤ I u := fun u ↦ by simp only [hI]; split_ifs <;> norm_num
  have h4 : ∑ u, runWeight K c u * I u ≤ k ^ #T * ∑ u, I u := by
    refine sum_runWeight_le hK hI0 fun u u' h ↦ ?_
    refine if_congr (forall₂_congr fun j hj ↦ ?_) rfl rfl
    have h6 : ∀ x ∈ condRuns bd r j, u x = u' x := fun x hx ↦ h x (mem_biUnion.2 ⟨j, hj, hx⟩)
    exact ⟨hdet.congr j u u' h6, hdet.congr j u' u fun x hx ↦ (h6 x hx).symm⟩
  have h5 : ∑ u, I u ≤ q ^ (Fintype.card E + #c) * ∏ x ∈ T, ξ x.val.1 := by
    have h6 := ConstraintCount.card_sat_le hdet (ξ := fun x ↦ ξ x.val.1) (fun x ↦ h0 _)
      (fun x ↦ h1 _) 𝒞 fun k hk ↦ hpay k (h𝒞 hk)
    rw [card_run] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [hI, sum_boole]
    congr 2
  refine h4.trans ((mul_le_mul_of_nonneg_left h5 (pow_nonneg hk0 _)).trans_eq ?_)
  rw [prod_mul_distrib, prod_const]
  ring

open scoped Classical in
/-- **The payment in the order of the time**, with one factor `k` for all conditions that are
satisfied by the value of one run. So the bound depends on `k κ / q` only. Every constraint has at
most `v` variables and every variable is in at most `m` constraints. -/
theorem pays_of_time (hK : IsStepKernel K k)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g') (hκ : 1 ≤ κ)
    (hval : ∀ p, ∀ e ∈ bd p, ∀ g, #(univ.filter fun x ↦ flat p (update g e x)) ≤ κ)
    {m v : ℕ} (hm : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ m) (hv : ∀ p, #(bd p) ≤ v) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hξ : ∀ e, ζ ≤ ξ e) (h1 : ∀ e, ξ e ≤ 1)
    (hpay : k * κ / (Fintype.card X : ℝ) ≤ ζ ^ (m * v + 2)) : Pays bd flat r K ξ := by
  intro c 𝒞 h𝒞
  have h0 : ∀ e, 0 ≤ ξ e := fun e ↦ hζ.trans (hξ e)
  have hlast : ∀ i : Run c, ∀ 𝒟 ⊆ conds (P := P) bd c, 𝒟.Nonempty →
      (∀ j ∈ 𝒟, i ∈ condRuns bd r j ∧ ∀ x ∈ condRuns bd r j, x.val.2 ≤ i.val.2) →
        k * κ / Fintype.card X ≤ ∏ x ∈ 𝒟.biUnion (condRuns bd r), ξ x.val.1 := fun i 𝒟 h𝒟 hne h ↦ by
    have hζ1 : ζ ≤ 1 := (hξ i.val.1).trans (h1 _)
    set A := (univ.filter fun p ↦ i.val.1 ∈ bd p).biUnion (fun p ↦
      (bd p).image fun e ↦ run c e i.val.2) ∪ {run c i.val.1 (slabOf r i.val.2), i} with hA
    have hsub : 𝒟.biUnion (condRuns bd r) ⊆ A := fun y hy ↦ by
      obtain ⟨j, hj, hyj⟩ := mem_biUnion.1 hy
      obtain ⟨hij, hjm⟩ := h j hj
      have hjc := (mem_filter.1 (h𝒟 hj)).2
      rcases j with ⟨x, p⟩ | x
      · have hx : x ∈ condRuns bd r (.inl (x, p)) := mem_image.2 ⟨x.val.1, hjc, run_self x⟩
        obtain ⟨e, he, hei⟩ := mem_image.1 hij
        have h2 : i.val.1 = e := by rw [← hei]; rfl
        have h3 : i.val.2 ≤ x.val.2 := by rw [← hei]; exact first_le c e x.val.2
        have h4 : x.val.2 = i.val.2 := le_antisymm (hjm x hx) h3
        refine mem_union_left _ (mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, h2 ▸ he⟩, ?_⟩)
        rw [← h4]
        exact hyj
      · have hx0 : x.val.2 ≠ 0 := hjc
        have hx : x ∈ condRuns bd r (.inr x) := by simp [condRuns, hx0]
        have h2 := hjm x hx
        simp only [condRuns, hx0, ite_false, mem_insert, mem_singleton] at hij hyj
        have h3 : i = x := by
          rcases hij with h3 | h3
          · exfalso
            have h4 : i.val.2 ≤ slabOf r x.val.2 := by rw [h3]; exact first_le c _ _
            exact absurd (h4.trans_lt (slabOf_lt r hx0)) (not_lt.2 h2)
          · exact h3
        refine mem_union_right _ ?_
        rw [h3]
        simpa using hyj
    have hcard : #(𝒟.biUnion (condRuns bd r)) ≤ m * v + 2 := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ card_le_two))
      exact (card_biUnion_le_card_mul _ _ v fun p _ ↦ card_image_le.trans (hv p)).trans
        (Nat.mul_le_mul_right v (hm _))
    calc _ ≤ ζ ^ (m * v + 2) := hpay
      _ ≤ ζ ^ #(𝒟.biUnion (condRuns bd r)) := pow_le_pow_of_le_one hζ hζ1 hcard
      _ = ∏ _x ∈ 𝒟.biUnion (condRuns bd r), ζ := (prod_const ζ).symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ hζ) fun x _ ↦ hξ _
  have hval' : ∀ y ∈ c, (run c y.1 (y.2 + 1)).val = (y.1, y.2 + 1) := fun y hy ↦
    Prod.ext rfl (first_succ_of_mem hy)
  have h2 := sum_edges_sat_le (determines (c := c) (r := r) (bd := bd) hflat hκ hval)
    (pred := fun x ↦ run c x.val.1 (x.val.2 - 1)) (rank := fun x ↦ x.val.2)
    (K := fun x ↦ K x.val.1) hK.one_le (fun _ ↦ hK.nonneg _) (fun _ ↦ hK.le _)
    (fun _ ↦ hK.sum_eq _) (ξ := fun x ↦ ξ x.val.1) (fun _ ↦ h0 _) (fun _ ↦ h1 _) hlast _ univ
    (c.image fun y ↦ run c y.1 (y.2 + 1)) 𝒞 rfl (subset_univ _) h𝒞 (subset_univ _) fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      rw [hval' y hy]
      exact Nat.lt_succ_of_le (first_le c y.1 y.2)
  simp only [prod_cuts_eq_runWeight, card_run] at h2
  exact h2

end Pays

/-! ### The sum over the bound runs -/

variable [Fintype X] {K : E → X → X → ℝ} {ξ : E → ℝ}

open scoped Classical in
/-- **The sum over the values of the runs**, with the weight of a kernel, by the set of the bound
ones. -/
theorem sum_bound_le (hK : ∀ e a b, 0 ≤ K e a b) (hpay : Pays bd flat r K ξ) {m : ℕ}
    (hm : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ m) (h0 : ∀ e, 0 ≤ ξ e)
    {F : Finset (Run c) → ℝ} (hF : ∀ S, 0 ≤ F S) :
    ∑ u : Run c → X, runWeight K c u * F (bound bd flat r u) ≤
      (Fintype.card X : ℝ) ^ (Fintype.card E + #c) *
        ∑ S, F S * ∏ x ∈ S, (2 ^ (m + 1) * ξ x.val.1) := by
  set q : ℝ := (Fintype.card X : ℝ) with hq
  set sat : (Run c → X) → Finset (Cond P c) := fun u ↦
    (conds bd c).filter fun k ↦ Holds flat r k u with hsat
  have hsub : ∀ u, sat u ∈ (conds bd c).powerset := fun u ↦ mem_powerset.2 (filter_subset _ _)
  have h2 : ∀ 𝒞 ∈ (conds bd c).powerset,
      ∑ u with sat u = 𝒞, runWeight K c u * F (bound bd flat r u) ≤
        q ^ (Fintype.card E + #c) * (F (𝒞.biUnion (condRuns bd r)) *
          ∏ x ∈ 𝒞.biUnion (condRuns bd r), ξ x.val.1) := fun 𝒞 h𝒞 ↦ by
    set T := 𝒞.biUnion (condRuns bd r) with hT
    set I : (Run c → X) → ℝ := fun u ↦ if ∀ j ∈ 𝒞, Holds flat r j u then 1 else 0 with hI
    have hI0 : ∀ u, 0 ≤ I u := fun u ↦ by simp only [hI]; split_ifs <;> norm_num
    have h3 : ∑ u with sat u = 𝒞, runWeight K c u * F (bound bd flat r u) ≤
        F T * ∑ u, runWeight K c u * I u := by
      rw [mul_sum, sum_filter]
      refine sum_le_sum fun u _ ↦ ?_
      split_ifs with hu
      · have h4 : I u = 1 := ite_eq_left fun j hj ↦ by
          rw [← hu] at hj
          exact (mem_filter.1 hj).2
        have h5 : bound bd flat r u = T := by rw [hT, ← hu, bound]
        rw [h4, h5, mul_one, mul_comm]
      · exact mul_nonneg (hF _) (mul_nonneg (runWeight_nonneg hK u) (hI0 u))
    have h4 := hpay c 𝒞 (mem_powerset.1 h𝒞)
    exact h3.trans ((mul_le_mul_of_nonneg_left h4 (hF T)).trans_eq (by ring))
  rw [← sum_fiberwise_of_maps_to (fun u _ ↦ hsub u)]
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  rw [← sum_fiberwise_of_maps_to (g := fun 𝒞 ↦ 𝒞.biUnion (condRuns bd r)) (fun 𝒞 _ ↦ mem_univ _)]
  refine sum_le_sum fun S _ ↦ ?_
  have h6 : ∀ 𝒞 ∈ (conds bd c).powerset.filter (fun 𝒞 ↦ 𝒞.biUnion (condRuns bd r) = S),
      F (𝒞.biUnion (condRuns bd r)) * ∏ x ∈ 𝒞.biUnion (condRuns bd r), ξ x.val.1 =
        F S * ∏ x ∈ S, ξ x.val.1 := fun 𝒞 h ↦ by rw [(mem_filter.1 h).2]
  have h7 : #((conds bd c).powerset.filter fun 𝒞 ↦ 𝒞.biUnion (condRuns bd r) = S) ≤
      2 ^ ((m + 1) * #S) := by
    have h8 : (conds bd c).powerset.filter (fun 𝒞 ↦ 𝒞.biUnion (condRuns bd r) = S) ⊆
        ((conds bd c).filter fun k ↦ condRuns bd r k ⊆ S).powerset := fun 𝒞 h ↦ by
      obtain ⟨h9, h10⟩ := mem_filter.1 h
      exact mem_powerset.2 fun k hk ↦ mem_filter.2 ⟨mem_powerset.1 h9 hk,
        h10 ▸ subset_biUnion_of_mem (condRuns bd r) hk⟩
    refine (card_le_card h8).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right two_pos (card_conds_le hm S)
  have hP : 0 ≤ ∏ x ∈ S, ξ x.val.1 := prod_nonneg fun x _ ↦ h0 _
  have h8 : ∏ x ∈ S, ((2 : ℝ) ^ (m + 1) * ξ x.val.1) =
      2 ^ ((m + 1) * #S) * ∏ x ∈ S, ξ x.val.1 := by
    rw [prod_mul_distrib, prod_const, ← pow_mul]
  rw [sum_congr rfl h6, sum_const, nsmul_eq_mul, h8]
  calc _ ≤ (2 : ℝ) ^ ((m + 1) * #S) * (F S * ∏ x ∈ S, ξ x.val.1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h7) (mul_nonneg (hF S) hP)
    _ = _ := by ring

end LGT.RunConstraints

end

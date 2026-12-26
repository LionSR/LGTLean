/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# The number of boundary links of a set of vertices of the torus

Let `C` be a set of vertices of the torus `(ℤ/L)^D`, and let `∂C` be the set of the links
`(x, i)`, from `x` to `x + e_i`, with exactly one end in `C` (`LGT.boundaryLinks`).

* If `C` is neither empty nor everything and `L ≥ D`, then `|∂C| ≥ 2 D`
  (`LGT.two_mul_le_card_boundaryLinks`).
* If `C` and its complement have at least two vertices each, `D ≥ 2` and `L ≥ 3`, `L ≥ D + 1`, then
  `|∂C| ≥ 2 D + 1` (`LGT.two_mul_lt_card_boundaryLinks`). One vertex and the complement of one
  vertex have `2 D` boundary links, so both exceptions are needed.

*Proof.* A line in the direction `i` that meets `C` and its complement has at least two boundary
links. If no line in one direction is of this kind, then `C` is invariant in this direction, and
there are `L` such lines in some other direction. Otherwise there is one in every direction; if
there is exactly one line `ℓ_i` in the direction `i`, then outside of `ℓ_i` either all vertices
belong to `C` or none.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function

namespace LGT

variable {D L : ℕ}

/-- A subset of a cycle that is neither empty nor everything has a step that leaves it. -/
theorem exists_step_of_ne [NeZero L] {p : ZMod L → Prop} {s s' : ZMod L} (hs : p s)
    (hs' : ¬ p s') : ∃ t, p t ∧ ¬ p (t + 1) := by
  by_contra! h
  have h1 : ∀ k : ℕ, p (s + k) := fun k ↦ by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      have := h _ ih
      rwa [add_assoc, ← Nat.cast_succ] at this
  refine hs' ?_
  have h2 := h1 (s' - s).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h2

variable [NeZero L] (C : Finset (Fin D → ZMod L))

/-- The links in the direction `i` that leave `C`. -/
def outLinks (i : Fin D) : Finset (Fin D → ZMod L) :=
  univ.filter fun x ↦ x ∈ C ∧ x + Pi.single i 1 ∉ C

/-- **The boundary links of a set of vertices**: those with exactly one end in the set. -/
def boundaryLinks : Finset ((Fin D → ZMod L) × Fin D) :=
  univ.filter fun e ↦ ¬ (e.1 ∈ C ↔ e.1 + Pi.single e.2 1 ∈ C)

theorem mem_outLinks {i : Fin D} {x : Fin D → ZMod L} :
    x ∈ outLinks C i ↔ x ∈ C ∧ x + Pi.single i 1 ∉ C := by simp [outLinks]

theorem mem_boundaryLinks {e : (Fin D → ZMod L) × Fin D} :
    e ∈ boundaryLinks C ↔ ¬ (e.1 ∈ C ↔ e.1 + Pi.single e.2 1 ∈ C) := by simp [boundaryLinks]

theorem boundaryLinks_compl : boundaryLinks Cᶜ = boundaryLinks C := by
  ext e
  simp only [mem_boundaryLinks, mem_compl]
  tauto

/-- The boundary links, direction by direction: those that leave `C` and those that enter it. -/
theorem card_boundaryLinks :
    #(boundaryLinks C) = ∑ i, (#(outLinks C i) + #(outLinks Cᶜ i)) := by
  have h1 : ∀ i, #(outLinks C i) + #(outLinks Cᶜ i) =
      #{x : Fin D → ZMod L | ¬ (x ∈ C ↔ x + Pi.single i 1 ∈ C)} := fun i ↦ by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_outLinks, mem_compl, mem_filter, mem_univ, true_and]
      tauto
    · refine disjoint_left.2 fun x h2 h3 ↦ ?_
      rw [mem_outLinks] at h2 h3
      exact mem_compl.1 h3.1 h2.1
  simp only [h1, boundaryLinks, card_filter]
  rw [Fintype.sum_prod_type, sum_comm]

variable {C}

/-- **A line that meets `C` and its complement** has a link that leaves `C`. -/
theorem exists_mem_outLinks {i : Fin D} {x : Fin D → ZMod L} {s s' : ZMod L}
    (hs : update x i s ∈ C) (hs' : update x i s' ∉ C) : ∃ t, update x i t ∈ outLinks C i := by
  obtain ⟨t, h1, h2⟩ := exists_step_of_ne (p := fun t ↦ update x i t ∈ C) hs hs'
  refine ⟨t, (mem_outLinks C).2 ⟨h1, ?_⟩⟩
  have h3 : update x i t + Pi.single i 1 = update x i (t + 1) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rwa [h3]

/-- The two kinds of boundary links of a line that meets `C` and its complement. -/
theorem one_le_card_outLinks {i : Fin D} {x : Fin D → ZMod L} {s s' : ZMod L}
    (hs : update x i s ∈ C) (hs' : update x i s' ∉ C) :
    1 ≤ #(outLinks C i) ∧ 1 ≤ #(outLinks Cᶜ i) := by
  obtain ⟨t, ht⟩ := exists_mem_outLinks hs hs'
  obtain ⟨t', ht'⟩ := exists_mem_outLinks (C := Cᶜ) (mem_compl.2 hs') (by simpa using hs)
  exact ⟨card_pos.2 ⟨_, ht⟩, card_pos.2 ⟨_, ht'⟩⟩

/-- If `C` is invariant in the direction `i`, then a line in another direction that meets `C` and its
complement gives `L` such lines. -/
theorem le_card_outLinks_of_invariant {i j : Fin D} (hij : i ≠ j)
    (hi : ∀ x s, update x i s ∈ C ↔ x ∈ C) {x : Fin D → ZMod L} {s s' : ZMod L}
    (hs : update x j s ∈ C) (hs' : update x j s' ∉ C) : L ≤ #(outLinks C j) := by
  have h1 : ∀ r : ZMod L, ∃ t, update (update x i r) j t ∈ outLinks C j := fun r ↦ by
    refine exists_mem_outLinks (s := s) (s' := s') ?_ ?_
    · rw [update_comm hij, hi]; exact hs
    · rw [update_comm hij, hi]; exact hs'
  choose t ht using h1
  have h2 := card_le_card_of_injOn (s := (univ : Finset (ZMod L)))
    (fun r ↦ update (update x i r) j (t r)) (fun r _ ↦ ht r) fun r _ r' _ h ↦ by
      have h3 := congrFun h i
      simpa [update_of_ne hij] using h3
  rwa [card_univ, ZMod.card] at h2

/-- A set that is neither empty nor everything has a line that meets it and its complement. -/
theorem exists_mixed_line (h0 : C.Nonempty) (h1 : Cᶜ.Nonempty) :
    ∃ (j : Fin D) (x : Fin D → ZMod L) (s s' : ZMod L), update x j s ∈ C ∧ update x j s' ∉ C := by
  by_contra! h
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  refine mem_compl.1 hb ?_
  have h2 : ∀ S : Finset (Fin D), (fun i ↦ if i ∈ S then b i else a i) ∈ C := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa using ha
    | insert i S hi ih =>
      have h3 := h i (fun i ↦ if i ∈ S then b i else a i) (a i) (b i) (by
        convert ih using 1
        funext k
        by_cases hk : k = i
        · subst hk; simp [hi]
        · simp [hk])
      convert h3 using 1
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
  simpa using h2 univ

/-- A direction without a line that meets `C` and its complement gives `2 L` boundary links. -/
theorem two_mul_size_le_card_boundaryLinks {i : Fin D}
    (hi : ∀ x s s', update x i s ∈ C → update x i s' ∈ C) (h0 : C.Nonempty) (h1 : Cᶜ.Nonempty) :
    2 * L ≤ #(boundaryLinks C) := by
  have hinv : ∀ x s, update x i s ∈ C ↔ x ∈ C := fun x s ↦ by
    constructor
    · intro h; simpa using hi x s (x i) h
    · intro h; exact hi x (x i) s (by simpa using h)
  obtain ⟨j, x, s, s', hs, hs'⟩ := exists_mixed_line h0 h1
  have hij : i ≠ j := by
    rintro rfl
    exact hs' (hi x s s' hs)
  have h2 := le_card_outLinks_of_invariant hij hinv hs hs'
  have h3 := le_card_outLinks_of_invariant (C := Cᶜ) hij (fun x s ↦ by simp [hinv])
    (mem_compl.2 hs') (by simpa using hs)
  rw [card_boundaryLinks]
  calc 2 * L ≤ #(outLinks C j) + #(outLinks Cᶜ j) := by omega
    _ ≤ _ := single_le_sum (f := fun i ↦ #(outLinks C i) + #(outLinks Cᶜ i))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)

/-- **At least `2 D` boundary links.** -/
theorem two_mul_le_card_boundaryLinks (hL : D ≤ L) (h0 : C.Nonempty) (h1 : Cᶜ.Nonempty) :
    2 * D ≤ #(boundaryLinks C) := by
  by_cases h : ∃ i : Fin D, ∀ x s s', update x i s ∈ C → update x i s' ∈ C
  · obtain ⟨i, hi⟩ := h
    have := two_mul_size_le_card_boundaryLinks hi h0 h1
    omega
  · push Not at h
    rw [card_boundaryLinks]
    calc 2 * D = ∑ _i : Fin D, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i _ ↦ by
        obtain ⟨x, s, s', hs, hs'⟩ := h i
        have := one_le_card_outLinks hs hs'
        omega

/-- If there is only one link in the direction `k` that leaves `C`, then two parallel lines in
another direction do not lie in `C` and in its complement. -/
theorem update_mem_of_card_le_one (hL : 2 ≤ L) {i k : Fin D} (hik : i ≠ k)
    (hk : #(outLinks C k) ≤ 1) {x : Fin D → ZMod L} {r : ZMod L}
    (hx : ∀ s, update x i s ∈ C) : ¬ ∀ s, update (update x k r) i s ∉ C := by
  intro hy
  have h1 : ∀ s : ZMod L, ∃ t, update (update x i s) k t ∈ outLinks C k := fun s ↦ by
    refine exists_mem_outLinks (s := x k) (s' := r) ?_ ?_
    · have h2 : update (update x i s) k (x k) = update x i s := by
        rw [update_eq_self_iff, update_of_ne hik.symm]
      rw [h2]
      exact hx s
    · rw [update_comm hik]
      exact hy s
  choose t ht using h1
  have h2 := card_le_card_of_injOn (s := (univ : Finset (ZMod L)))
    (fun s ↦ update (update x i s) k (t s)) (fun s _ ↦ ht s) fun s _ s' _ h ↦ by
      have h3 := congrFun h i
      simpa [update_of_ne hik] using h3
  rw [card_univ, ZMod.card] at h2
  omega

/-- **One line.** If exactly one link leaves `C` in every direction and one enters it, then for
every direction `i` there is a line in this direction that contains `C` or its complement. -/
theorem exists_line_of_card_le_one (hL : 2 ≤ L) (hD : 2 ≤ D)
    (h : ∀ k, #(outLinks C k) ≤ 1 ∧ #(outLinks Cᶜ k) ≤ 1)
    (hm : ∀ i : Fin D, ∃ (x : Fin D → ZMod L) (s s' : ZMod L),
      update x i s ∈ C ∧ update x i s' ∉ C) (i : Fin D) :
    ∃ a : Fin D → ZMod L, (∀ c ∈ C, ∀ k ≠ i, c k = a k) ∨ ∀ c ∉ C, ∀ k ≠ i, c k = a k := by
  obtain ⟨a, s₀, s₁, hs₀, hs₁⟩ := hm i
  refine ⟨a, ?_⟩
  -- a line outside of the line through `a` lies in `C` or in its complement
  have hline : ∀ x : Fin D → ZMod L, (∃ k ≠ i, x k ≠ a k) →
      (∀ s, update x i s ∈ C) ∨ ∀ s, update x i s ∉ C := fun x ⟨k, hk, hxk⟩ ↦ by
    by_contra! hx
    obtain ⟨⟨s, hs⟩, s', hs'⟩ := hx
    obtain ⟨t, ht⟩ := exists_mem_outLinks hs' hs
    obtain ⟨t', ht'⟩ := exists_mem_outLinks hs₀ hs₁
    have h1 := congrFun (card_le_one.1 (h i).1 _ ht _ ht') k
    rw [update_of_ne hk, update_of_ne hk] at h1
    exact hxk h1
  obtain ⟨j, hj⟩ : ∃ j : Fin D, j ≠ i := by
    have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
    exact exists_ne i
  -- all lines outside of it are of the same kind as the line through `a + e_j`
  set y : Fin D → ZMod L := update a j (a j + 1) with hy
  have hone : a j + 1 ≠ a j := by
    have : Fact (1 < L) := ⟨hL⟩
    simp
  have hstep : ∀ (x : Fin D → ZMod L) (k : Fin D) (r : ZMod L), k ≠ i →
      (∃ k ≠ i, x k ≠ a k) → (∃ k' ≠ i, update x k r k' ≠ a k') →
        (∀ s, update x i s ∈ C) → ∀ s, update (update x k r) i s ∈ C :=
    fun x k r hk _ hx' hxC ↦ (hline _ hx').resolve_right
      (update_mem_of_card_le_one hL hk.symm (h k).1 hxC)
  have hstep' : ∀ (x : Fin D → ZMod L) (k : Fin D) (r : ZMod L), k ≠ i →
      (∃ k ≠ i, x k ≠ a k) → (∃ k' ≠ i, update x k r k' ≠ a k') →
        (∀ s, update x i s ∉ C) → ∀ s, update (update x k r) i s ∉ C :=
    fun x k r hk _ hx' hxC ↦ (hline _ hx').resolve_left fun h1 ↦ by
      refine update_mem_of_card_le_one (C := Cᶜ) hL hk.symm (h k).2 (x := x) (r := r)
        (fun s ↦ mem_compl.2 (hxC s)) fun s ↦ ?_
      simpa using h1 s
  have hpath : ∀ x : Fin D → ZMod L, (∃ k ≠ i, x k ≠ a k) → ∀ S : Finset (Fin D), i ∉ S → j ∉ S →
      ((∀ s, update x i s ∈ C) → ∀ s, update (fun k ↦ if k = j then a j + 1 else
        if k ∈ S then a k else x k) i s ∈ C) ∧
      ((∀ s, update x i s ∉ C) → ∀ s, update (fun k ↦ if k = j then a j + 1 else
        if k ∈ S then a k else x k) i s ∉ C) := fun x hx S ↦ by
    have hoff : ∀ z : Fin D → ZMod L, z j = a j + 1 → ∃ k ≠ i, z k ≠ a k :=
      fun z hz ↦ ⟨j, hj, by rw [hz]; exact hone⟩
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      have h1 : (fun k ↦ if k = j then a j + 1 else if k ∈ (∅ : Finset (Fin D)) then a k else x k) =
          update x j (a j + 1) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      rw [h1]
      exact ⟨hstep x j _ hj hx (hoff _ (by simp)), hstep' x j _ hj hx (hoff _ (by simp))⟩
    | insert k S hk ih =>
      intro hiS hjS
      rw [mem_insert, not_or] at hiS hjS
      obtain ⟨h2, h3⟩ := ih hiS.2 hjS.2
      have h1 : (fun l ↦ if l = j then a j + 1 else if l ∈ insert k S then a l else x l) =
          update (fun l ↦ if l = j then a j + 1 else if l ∈ S then a l else x l) k (a k) := by
        funext l
        by_cases hl : l = k
        · subst hl; simp [Ne.symm hjS.1]
        · simp [hl]
      rw [h1]
      have h4 := hoff (fun l ↦ if l = j then a j + 1 else if l ∈ S then a l else x l) (by simp)
      have h5 := hoff (update (fun l ↦ if l = j then a j + 1 else if l ∈ S then a l else x l) k
        (a k)) (by rw [update_of_ne hjS.1]; simp)
      exact ⟨fun h ↦ hstep _ k _ (Ne.symm hiS.1) h4 h5 (h2 h),
        fun h ↦ hstep' _ k _ (Ne.symm hiS.1) h4 h5 (h3 h)⟩
  have hend : ∀ x : Fin D → ZMod L, ∀ s, update (fun k ↦ if k = j then a j + 1 else
      if k ∈ (univ.erase i).erase j then a k else x k) i s = update y i s := fun x s ↦ by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · by_cases hk' : k = j
      · subst hk'; simp [hy, hk]
      · simp [hy, hk, hk']
  have hyoff : ∃ k ≠ i, y k ≠ a k := ⟨j, hj, by simp only [hy, update_self]; exact hone⟩
  rcases hline y hyoff with hyC | hyC
  · right
    intro c hc
    by_contra! hc'
    obtain ⟨k, hk, hck⟩ := hc'
    rcases hline c ⟨k, hk, hck⟩ with h1 | h1
    · exact hc (by simpa using h1 (c i))
    · have h2 := (hpath c ⟨k, hk, hck⟩ ((univ.erase i).erase j) (by simp) (by simp)).2 h1 0
      rw [hend] at h2
      exact h2 (hyC 0)
  · left
    intro c hc
    by_contra! hc'
    obtain ⟨k, hk, hck⟩ := hc'
    rcases hline c ⟨k, hk, hck⟩ with h1 | h1
    · have h2 := (hpath c ⟨k, hk, hck⟩ ((univ.erase i).erase j) (by simp) (by simp)).1 h1 0
      rw [hend] at h2
      exact hyC 0 h2
    · exact h1 (c i) (by simpa using hc)

/-- **At least `2 D + 1` boundary links**, if `C` and its complement have two vertices each. -/
theorem two_mul_lt_card_boundaryLinks (hL : D + 1 ≤ L) (hL3 : 3 ≤ L) (hD : 2 ≤ D)
    (h0 : 1 < #C) (h1 : 1 < #Cᶜ) : 2 * D < #(boundaryLinks C) := by
  have hC : C.Nonempty := card_pos.1 (by omega)
  have hC' : Cᶜ.Nonempty := card_pos.1 (by omega)
  by_cases h : ∃ i : Fin D, ∀ x s s', update x i s ∈ C → update x i s' ∈ C
  · obtain ⟨i, hi⟩ := h
    have := two_mul_size_le_card_boundaryLinks hi hC hC'
    omega
  push Not at h
  by_contra! hle
  have hone : ∀ k, 1 ≤ #(outLinks C k) ∧ 1 ≤ #(outLinks Cᶜ k) := fun k ↦ by
    obtain ⟨x, s, s', hs, hs'⟩ := h k
    exact one_le_card_outLinks hs hs'
  have hcard : ∀ k, #(outLinks C k) ≤ 1 ∧ #(outLinks Cᶜ k) ≤ 1 := fun k ↦ by
    rw [card_boundaryLinks, ← add_sum_erase _ _ (mem_univ k)] at hle
    have h2 : 2 * (D - 1) ≤ ∑ i ∈ univ.erase k, (#(outLinks C i) + #(outLinks Cᶜ i)) := by
      calc 2 * (D - 1) = ∑ _i ∈ univ.erase k, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun i _ ↦ by have := hone i; omega
    have := hone k
    omega
  have hline := exists_line_of_card_le_one (by omega) hD hcard h
  have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin D)
  obtain ⟨a, ha⟩ := hline i
  obtain ⟨b, hb⟩ := hline j
  -- a set in two lines has at most one vertex
  have hsub : ∀ S : Finset (Fin D → ZMod L), (∀ c ∈ S, ∀ k ≠ i, c k = a k) →
      (∀ c ∈ S, ∀ k ≠ j, c k = b k) → #S ≤ 1 := fun S h2 h3 ↦ by
    refine card_le_one.2 fun c hc c' hc' ↦ funext fun k ↦ ?_
    by_cases hk : k = i
    · have hk' : k ≠ j := fun h ↦ hij (hk.symm.trans h)
      rw [h3 c hc k hk', h3 c' hc' k hk']
    · rw [h2 c hc k hk, h2 c' hc' k hk]
  -- two lines do not cover the torus
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ZMod L, r ≠ a j ∧ r ≠ b j := by
    have h4 : #({a j, b j} : Finset (ZMod L)) < #(univ : Finset (ZMod L)) := by
      rw [card_univ, ZMod.card]
      exact (card_le_two).trans_lt (by omega)
    obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card h4
    simp only [mem_insert, mem_singleton, not_or] at hr
    exact ⟨r, hr.1, hr.2⟩
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ZMod L, t ≠ a i ∧ t ≠ b i := by
    have h4 : #({a i, b i} : Finset (ZMod L)) < #(univ : Finset (ZMod L)) := by
      rw [card_univ, ZMod.card]
      exact (card_le_two).trans_lt (by omega)
    obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card h4
    simp only [mem_insert, mem_singleton, not_or] at ht
    exact ⟨t, ht.1, ht.2⟩
  set z : Fin D → ZMod L := update (update a j r) i t with hz
  have hz1 : z j ≠ a j := by simp [hz, update_of_ne hij.symm, hr1]
  have hz2 : z i ≠ b i := by simp [hz, ht2]
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have := hsub C ha hb
    omega
  · by_cases hzC : z ∈ C
    · exact hz1 (ha z hzC j hij.symm)
    · exact hz2 (hb z hzC i hij)
  · by_cases hzC : z ∈ C
    · exact hz2 (hb z hzC i hij)
    · exact hz1 (ha z hzC j hij.symm)
  · have := hsub Cᶜ (fun c hc ↦ ha c (mem_compl.1 hc)) fun c hc ↦ hb c (mem_compl.1 hc)
    omega

end LGT

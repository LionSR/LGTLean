/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.EastModel.Frozen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The number of frozen sites of the particle-conserving East model

Let `numRecords` be the number of records of the walk up to the site `L`, and `numStarts` the number
of particles that directly follow a record or the left end of the chain. The number of frozen sites
of the chain is `numRecords + (r + 1) numStarts`, up to `r` and, from above, the length of the full
block at the right end of the chain (`le_numFrozen_add`, `numFrozen_le`).

The number of records is minus the minimum of the walk (`exists_walk_eq_neg_numRecords`).
-/

open Finset

namespace LGT.EastModel

open Classical in
/-- The number of frozen sites. -/
noncomputable def numFrozen (r L : ℕ) (S : Finset ℕ) : ℕ := #{j ∈ Icc 1 L | Frozen r L S j}

/-- A record, or the left end of the chain. -/
def IsLow (r : ℕ) (S : Finset ℕ) (i : ℕ) : Prop := i = 0 ∨ IsRecord r S i

open Classical in
/-- The number of records up to the site `i`. -/
noncomputable def numRecords (r : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ := #{j ∈ Icc 1 i | IsRecord r S j}

open Classical in
/-- The number of particles that follow a record or the left end of the chain. -/
noncomputable def numStarts (r L : ℕ) (S : Finset ℕ) : ℕ := #{i ∈ range L | IsLow r S i ∧ i + 1 ∈ S}

/-- The length of the full block at the right end of the chain. -/
def tail (L : ℕ) (S : Finset ℕ) : ℕ := #{j ∈ Icc 1 L | ∀ k ∈ Icc j L, k ∈ S}

variable {r L : ℕ} {S : Finset ℕ}

theorem isLow_succ_iff {i : ℕ} (h : IsLow r S i) : IsLow r S (i + 1) ↔ i + 1 ∉ S := by
  constructor
  · rintro (h' | h')
    · omega
    · exact h'.notMem
  · exact fun h' ↦ .inr (isRecord_succ h h')

open Classical in
/-- The number of ends of regions between records. -/
noncomputable def numEnds (r L : ℕ) (S : Finset ℕ) : ℕ :=
  #{i ∈ range L | ¬IsLow r S i ∧ IsLow r S (i + 1)}

theorem numStarts_sub_numEnds :
    numEnds r L S ≤ numStarts r L S ∧ numStarts r L S ≤ numEnds r L S + 1 := by
  classical
  have h (L : ℕ) : (numStarts r L S : ℤ) + (if IsLow r S L then 1 else 0) = numEnds r L S + 1 := by
    induction L with
    | zero =>
      simp only [numStarts, numEnds, range_zero, filter_empty, card_empty]
      simp [IsLow]
    | succ L ih =>
      have h1 : numStarts r (L + 1) S =
          numStarts r L S + if IsLow r S L ∧ L + 1 ∈ S then 1 else 0 := by
        rw [numStarts, range_add_one, filter_insert]
        split_ifs
        · rw [card_insert_of_notMem (by simp), numStarts]
        · rw [numStarts, add_zero]
      have h2 : numEnds r (L + 1) S =
          numEnds r L S + if ¬IsLow r S L ∧ IsLow r S (L + 1) then 1 else 0 := by
        rw [numEnds, range_add_one, filter_insert]
        split_ifs
        · rw [card_insert_of_notMem (by simp), numEnds]
        · rw [numEnds, add_zero]
      rw [h1, h2]
      push_cast
      by_cases h3 : IsLow r S L
      · have h4 := isLow_succ_iff h3
        by_cases h5 : L + 1 ∈ S
        · have h6 : ¬IsLow r S (L + 1) := fun h ↦ h4.1 h h5
          simp only [h3, h5, h6, and_self, not_true_eq_false, ite_true, ite_false] at ih ⊢
          omega
        · have h6 := h4.2 h5
          simp only [h3, h5, h6, and_false, not_true_eq_false, false_and, ite_true, ite_false]
            at ih ⊢
          omega
      · by_cases h6 : IsLow r S (L + 1)
        · simp only [h3, h6, false_and, not_false_eq_true, and_self, ite_true, ite_false] at ih ⊢
          omega
        · simp only [h3, h6, false_and, and_false, ite_false] at ih ⊢
          omega
  have h := h L
  split_ifs at h <;> omega

/-- The sites before the end of a region are not records. -/
theorem not_isLow_sub {i d : ℕ} (h : IsRecord r S (i + 1)) (h' : ¬IsLow r S i) (hd : d < r) :
    ¬IsLow r S (i - d) := by
  intro h1
  have key (k : ℕ) (hk : i - d + k ≤ i) : IsLow r S (i - d + k) := by
    induction k with
    | zero => exact h1
    | succ k ih =>
      refine (isLow_succ_iff (ih (by omega))).2 (notMem_of_isRecord h ?_ ?_ ?_) <;> omega
  have := key (i - (i - d)) (by omega)
  rw [show i - d + (i - (i - d)) = i by omega] at this
  exact h' this

open Classical in
theorem numRecords_eq_card_low : numRecords r S L = #{i ∈ range L | IsRecord r S (i + 1)} := by
  rw [numRecords]
  refine (card_bij (fun i _ ↦ i + 1) ?_ ?_ ?_).symm
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    refine ⟨j - 1, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    rw [Nat.sub_add_cancel hj.1.1]
    exact ⟨by omega, hj.2⟩

/-- The lower bound for the number of frozen sites. -/
theorem le_numFrozen_add :
    numRecords r S L + (r + 1) * numStarts r L S ≤ numFrozen r L S + r := by
  classical
  let A := {j ∈ Icc 1 L | IsRecord r S j}
  let E := {i ∈ range L | ¬IsLow r S i ∧ IsLow r S (i + 1)}
  let B := (E ×ˢ range r).image fun x ↦ x.1 - x.2
  let F := {i ∈ range L | IsLow r S i ∧ i + 1 ∈ S}.image (· + 1)
  have hE {i : ℕ} (hi : i ∈ E) : i < L ∧ ¬IsLow r S i ∧ IsRecord r S (i + 1) := by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hi
    exact ⟨mem_range.1 h1, h2, h3.resolve_left (by omega)⟩
  have hB {j : ℕ} (hj : j ∈ B) : ∃ i d, i ∈ E ∧ d < r ∧ i - d = j ∧ ¬IsLow r S j ∧ 1 ≤ j := by
    obtain ⟨⟨i, d⟩, h1, rfl⟩ := mem_image.1 hj
    obtain ⟨h2, h3⟩ := mem_product.1 h1
    have h4 := not_isLow_sub (hE h2).2.2 (hE h2).2.1 (mem_range.1 h3)
    refine ⟨i, d, h2, mem_range.1 h3, rfl, h4, ?_⟩
    by_contra h5
    exact h4 (.inl (by simp only at h5 ⊢; omega))
  have hBcard : #B = r * #E := by
    rw [card_image_of_injOn, card_product, card_range, mul_comm]
    rintro ⟨i, d⟩ h1 ⟨i', d'⟩ h2 h
    obtain ⟨h1, h3⟩ := mem_product.1 h1
    obtain ⟨h2, h4⟩ := mem_product.1 h2
    simp only [mem_range] at h1 h2 h3 h4 h
    have key {i d i' d' : ℕ} (h1 : i ∈ E) (h2 : i' ∈ E) (hd' : d' < r) (h : i - d = i' - d') :
        ¬i < i' := by
      intro hlt
      have h5 := not_isLow_sub (hE h2).2.2 (hE h2).2.1 hd'
      refine not_isLow_sub (d := i' - (i + 1)) (hE h2).2.2 (hE h2).2.1 ?_ ?_
      · have : i' - d' ≠ 0 := fun h0 ↦ h5 (.inl h0)
        omega
      · rw [show i' - (i' - (i + 1)) = i + 1 by omega]
        exact .inr (hE h1).2.2
    have h5 := key h1 h2 h4 h
    have h6 := key h2 h1 h3 h.symm
    have h7 : i = i' := by omega
    subst h7
    have h8 := not_isLow_sub (hE h1).2.2 (hE h1).2.1 h3
    have h9 : i - d ≠ 0 := fun h0 ↦ h8 (.inl h0)
    simp only [Prod.mk.injEq, true_and]
    omega
  have hFcard : #F = numStarts r L S := card_image_of_injective _ (add_left_injective 1)
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨-, -, -, -, -, h, -⟩ := hB hj'
    exact h (.inr (mem_filter.1 hj).2)
  have hfirst {j : ℕ} (hj : j ∈ F) : IsFirstSite r S j ∧ j ≤ L := by
    obtain ⟨i, h1, rfl⟩ := mem_image.1 hj
    obtain ⟨h2, h3, h4⟩ := mem_filter.1 h1
    refine ⟨⟨by omega, ?_, fun h ↦ h.notMem h4⟩, by have := mem_range.1 h2; omega⟩
    exact h3.imp (fun h ↦ by omega) fun h ↦ by simpa using h
  have hhole {j : ℕ} (hj : j ∈ A ∪ B) : IsHoleSite r S j ∧ j ≤ L := by
    rcases mem_union.1 hj with hj | hj
    · obtain ⟨h1, h2⟩ := mem_filter.1 hj
      obtain ⟨h3, h4⟩ := mem_Icc.1 h1
      exact ⟨⟨h3, j, h2, le_rfl, by omega⟩, h4⟩
    · obtain ⟨i, d, h1, h2, rfl, -, h4⟩ := hB hj
      have := (hE h1).1
      exact ⟨⟨h4, i + 1, (hE h1).2.2, by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint (A ∪ B) F := by
    rw [disjoint_left]
    intro j hj hj'
    exact (hhole hj).1.notMem (hfirst hj').1.mem
  have hsub : (A ∪ B) ∪ F ⊆ {j ∈ Icc 1 L | Frozen r L S j} := by
    intro j hj
    rcases mem_union.1 hj with hj | hj
    · obtain ⟨h1, h2⟩ := hhole hj
      exact mem_filter.2 ⟨mem_Icc.2 ⟨h1.1, h2⟩, h1.frozen⟩
    · obtain ⟨h1, h2⟩ := hfirst hj
      exact mem_filter.2 ⟨mem_Icc.2 ⟨h1.1, h2⟩, h1.frozen⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_union_of_disjoint hAB, hBcard, hFcard] at h1
  have h2 := (numStarts_sub_numEnds (r := r) (L := L) (S := S)).2
  have h3 : #E = numEnds r L S := rfl
  have h4 : #A = numRecords r S L := rfl
  have h5 : #{j ∈ Icc 1 L | Frozen r L S j} = numFrozen r L S := rfl
  rw [h3, h4, h5] at h1
  have h6 := Nat.mul_le_mul_left r h2
  linarith

/-- The upper bound for the number of frozen sites. -/
theorem numFrozen_le (hr : 1 ≤ r) (hS : S ⊆ Icc 1 L) :
    numFrozen r L S ≤ numRecords r S L + (r + 1) * numStarts r L S + r + tail L S := by
  classical
  let A := {j ∈ Icc 1 L | IsRecord r S j}
  let E := {i ∈ range L | ¬IsLow r S i ∧ IsLow r S (i + 1)}
  let B := (E ×ˢ range r).image fun x ↦ x.1 - x.2
  let F := {i ∈ range L | IsLow r S i ∧ i + 1 ∈ S}.image (· + 1)
  let D := Ioc (L - r) L
  let R := {j ∈ Icc 1 L | ∀ k ∈ Icc j L, k ∈ S}
  have hsub : ({j ∈ Icc 1 L | Frozen r L S j} : Finset ℕ) ⊆ (((A ∪ B) ∪ F) ∪ D) ∪ R := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    simp only [mem_union]
    by_cases hjS : j ∈ S
    · rcases h2.isFirstSite_or hr hS h3 h4 hjS with h | h
      · refine .inl (.inl (.inr (mem_image.2 ⟨j - 1, mem_filter.2 ⟨mem_range.2 (by omega), ?_, ?_⟩,
          Nat.sub_add_cancel h3⟩)))
        · exact h.2.1.imp (fun h ↦ by omega) id
        · rwa [Nat.sub_add_cancel h3]
      · refine .inr (mem_filter.2 ⟨h1, fun k hk ↦ ?_⟩)
        exact h k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2
    · by_cases hD : L < j + r
      · exact .inl (.inr (mem_Ioc.2 ⟨by omega, h4⟩))
      obtain ⟨-, i, hi, hji, hij⟩ := (h2.isHoleSite_or hr hS h3 h4 hjS).resolve_right hD
      obtain ⟨m, hm, hmin⟩ := exists_min_image {x ∈ Icc j i | IsRecord r S x} id
        ⟨i, mem_filter.2 ⟨mem_Icc.2 ⟨hji, le_rfl⟩, hi⟩⟩
      obtain ⟨h5, h6⟩ := mem_filter.1 hm
      obtain ⟨h7, h8⟩ := mem_Icc.1 h5
      refine .inl (.inl (.inl ?_))
      rcases h7.eq_or_lt with rfl | h7
      · exact .inl (mem_filter.2 ⟨h1, h6⟩)
      · right
        refine mem_image.2 ⟨(m - 1, m - 1 - j), mem_product.2 ⟨mem_filter.2
          ⟨mem_range.2 (by omega), ?_, ?_⟩, mem_range.2 (by simp only; omega)⟩, by simp only; omega⟩
        · rintro (h | h)
          · omega
          · have := hmin (m - 1) (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h⟩)
            simp only [id] at this
            omega
        · rw [Nat.sub_add_cancel (by omega)]
          exact .inr h6
  have h1 := card_le_card hsub
  have h2 := card_union_le (((A ∪ B) ∪ F) ∪ D) R
  have h3 := card_union_le ((A ∪ B) ∪ F) D
  have h4 := card_union_le (A ∪ B) F
  have h5 := card_union_le A B
  have h6 : #B ≤ #E * r := card_image_le.trans (by rw [card_product, card_range])
  have h7 : #F ≤ numStarts r L S := card_image_le
  have h8 : #D ≤ r := by rw [Nat.card_Ioc]; omega
  have h9 : #E ≤ numStarts r L S := (numStarts_sub_numEnds (r := r) (L := L) (S := S)).1
  have h10 : #A = numRecords r S L := rfl
  have h11 : #R = tail L S := rfl
  have h12 : #{j ∈ Icc 1 L | Frozen r L S j} = numFrozen r L S := rfl
  have h13 := Nat.mul_le_mul_right r h9
  rw [h12] at h1
  linarith

/-! ### Records and the minimum of the walk -/

theorem numRecords_succ (i : ℕ) [Decidable (IsRecord r S (i + 1))] :
    numRecords r S (i + 1) = numRecords r S i + if IsRecord r S (i + 1) then 1 else 0 := by
  classical
  rw [numRecords_eq_card_low, numRecords_eq_card_low, range_add_one, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp)]
  · rw [add_zero]

/-- The number of records is minus the minimum of the walk. -/
theorem walk_ge_neg_numRecords (i : ℕ) : (∀ k ≤ i, -(numRecords r S i : ℤ) ≤ walk r S k) ∧
    ∃ k ≤ i, walk r S k = -(numRecords r S i : ℤ) := by
  classical
  induction i with
  | zero => exact ⟨fun k hk ↦ by simp [Nat.le_zero.1 hk], 0, le_rfl, by simp [numRecords]⟩
  | succ i ih =>
    obtain ⟨h1, k₀, hk₀, h2⟩ := ih
    rw [numRecords_succ]
    have h3 := walk_ge (r := r) (S := S) (show i ≤ i + 1 by omega)
    push_cast at h3 ⊢
    by_cases h : IsRecord r S (i + 1)
    · have h4 := h.2 k₀ (by omega)
      have h5 := h1 i le_rfl
      simp only [h, ite_true]
      refine ⟨fun k hk ↦ ?_, i + 1, le_rfl, by omega⟩
      rcases (show k ≤ i ∨ k = i + 1 by omega) with hk | rfl
      · have := h1 k hk
        omega
      · omega
    · simp only [h, ite_false, add_zero]
      refine ⟨fun k hk ↦ ?_, k₀, by omega, h2⟩
      rcases (show k ≤ i ∨ k = i + 1 by omega) with hk | rfl
      · exact h1 k hk
      · by_contra hlt
        exact h ⟨by omega, fun k hk ↦ by have := h1 k (by omega); omega⟩

/-- The walk in terms of the number of particles. -/
theorem walk_eq_card (i : ℕ) :
    walk r S i = (r + 1) * (#{j ∈ Icc 1 i | j ∈ S} : ℤ) - i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [walk_succ, ih, ← insert_Icc_right_eq_Icc_add_one (by omega), filter_insert]
    split_ifs
    · rw [card_insert_of_notMem (by simp)]
      push_cast
      ring
    · push_cast
      ring

end LGT.EastModel

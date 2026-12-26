/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic

/-!
# Sums over perfect matchings

For finite sets `E` and `O` and weights `U i j`, `LGT.matchingSum U E O` is the sum over all perfect
matchings of `E` and `O` of the product of the weights, the permanent of the block of `U` with the
rows in `E` and the columns in `O`.

* `LGT.matchingSum_eq_row`, `LGT.matchingSum_eq_column`: the expansions of Laplace.
* `LGT.matchingSum_insert`: the expansion with respect to a new row and a new column.
* `LGT.sum_matchings_mul`: the sum of a function of the pairs of a matching.

Mathlib has the permanent of a square matrix with one index type (`Matrix.permanent`). Here the two
sets vary, and the matchings themselves are needed for the energies. The statements mention no gauge
theory; the file moves to QICLean.
-/

open Finset

namespace LGT

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- `π` is a perfect matching of `E` and `O`. -/
structure IsMatching (E : Finset I) (O : Finset J) (π : Finset (I × J)) : Prop where
  mem : ∀ p ∈ π, p.1 ∈ E ∧ p.2 ∈ O
  row : ∀ i ∈ E, ∃ j, (i, j) ∈ π
  column : ∀ j ∈ O, ∃ i, (i, j) ∈ π
  row_unique : ∀ i j j', (i, j) ∈ π → (i, j') ∈ π → j = j'
  column_unique : ∀ i i' j, (i, j) ∈ π → (i', j) ∈ π → i = i'

open Classical in
/-- The perfect matchings of `E` and `O`. -/
noncomputable def matchings (E : Finset I) (O : Finset J) : Finset (Finset (I × J)) :=
  {π ∈ (E ×ˢ O).powerset | IsMatching E O π}

variable {E : Finset I} {O : Finset J} {π : Finset (I × J)} {U : I → J → ℝ}

theorem mem_matchings : π ∈ matchings E O ↔ IsMatching E O π := by
  classical
  rw [matchings, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h p hp ↦ mem_product.2 (h.mem p hp)

/-- The sum over the perfect matchings of the products of the weights. -/
noncomputable def matchingSum (U : I → J → ℝ) (E : Finset I) (O : Finset J) : ℝ :=
  ∑ π ∈ matchings E O, ∏ p ∈ π, U p.1 p.2

namespace IsMatching

theorem erase (h : IsMatching E O π) {i : I} {j : J} (hp : (i, j) ∈ π) :
    IsMatching (E.erase i) (O.erase j) (π.erase (i, j)) where
  mem p hq := by
    obtain ⟨h1, h2⟩ := mem_erase.1 hq
    refine ⟨mem_erase.2 ⟨fun h3 ↦ h1 ?_, (h.mem p h2).1⟩,
      mem_erase.2 ⟨fun h3 ↦ h1 ?_, (h.mem p h2).2⟩⟩
    · have h4 : (i, p.2) ∈ π := by rw [← h3]; exact h2
      exact Prod.ext h3 (h.row_unique _ _ _ h4 hp)
    · have h4 : (p.1, j) ∈ π := by rw [← h3]; exact h2
      exact Prod.ext (h.column_unique _ _ _ h4 hp) h3
  row i' hi' := by
    obtain ⟨h1, h2⟩ := mem_erase.1 hi'
    obtain ⟨j', h3⟩ := h.row i' h2
    exact ⟨j', mem_erase.2 ⟨fun h4 ↦ h1 (congrArg Prod.fst h4), h3⟩⟩
  column j' hj' := by
    obtain ⟨h1, h2⟩ := mem_erase.1 hj'
    obtain ⟨i', h3⟩ := h.column j' h2
    exact ⟨i', mem_erase.2 ⟨fun h4 ↦ h1 (congrArg Prod.snd h4), h3⟩⟩
  row_unique a b b' h1 h2 := h.row_unique a b b' (mem_of_mem_erase h1) (mem_of_mem_erase h2)
  column_unique a a' b h1 h2 := h.column_unique a a' b (mem_of_mem_erase h1) (mem_of_mem_erase h2)

theorem insert {i : I} {j : J} (h : IsMatching (E.erase i) (O.erase j) π) (hi : i ∈ E)
    (hj : j ∈ O) : IsMatching E O (insert (i, j) π) where
  mem p hp := by
    rcases mem_insert.1 hp with rfl | hp
    · exact ⟨hi, hj⟩
    · exact ⟨mem_of_mem_erase (h.mem p hp).1, mem_of_mem_erase (h.mem p hp).2⟩
  row i' hi' := by
    by_cases h1 : i' = i
    · exact ⟨j, mem_insert.2 (.inl (by rw [h1]))⟩
    · obtain ⟨j', h2⟩ := h.row i' (mem_erase.2 ⟨h1, hi'⟩)
      exact ⟨j', mem_insert_of_mem h2⟩
  column j' hj' := by
    by_cases h1 : j' = j
    · exact ⟨i, mem_insert.2 (.inl (by rw [h1]))⟩
    · obtain ⟨i', h2⟩ := h.column j' (mem_erase.2 ⟨h1, hj'⟩)
      exact ⟨i', mem_insert_of_mem h2⟩
  row_unique a b b' h1 h2 := by
    rcases mem_insert.1 h1 with h1 | h1 <;> rcases mem_insert.1 h2 with h2 | h2
    · rw [Prod.mk.injEq] at h1 h2
      rw [h1.2, h2.2]
    · rw [Prod.mk.injEq] at h1
      exact absurd h1.1 (ne_of_mem_erase (h.mem _ h2).1)
    · rw [Prod.mk.injEq] at h2
      exact absurd h2.1 (ne_of_mem_erase (h.mem _ h1).1)
    · exact h.row_unique a b b' h1 h2
  column_unique a a' b h1 h2 := by
    rcases mem_insert.1 h1 with h1 | h1 <;> rcases mem_insert.1 h2 with h2 | h2
    · rw [Prod.mk.injEq] at h1 h2
      rw [h1.1, h2.1]
    · rw [Prod.mk.injEq] at h1
      exact absurd h1.2 (ne_of_mem_erase (h.mem _ h2).2)
    · rw [Prod.mk.injEq] at h2
      exact absurd h2.2 (ne_of_mem_erase (h.mem _ h1).2)
    · exact h.column_unique a a' b h1 h2

/-- A sum over the rows is a sum over the pairs. -/
theorem sum_row (h : IsMatching E O π) {M : Type*} [AddCommMonoid M] (g : I → M) :
    ∑ i ∈ E, g i = ∑ p ∈ π, g p.1 := by
  refine (sum_nbij Prod.fst (fun p hp ↦ (h.mem p hp).1) (fun p hp q hq hpq ↦ ?_) (fun i hi ↦ ?_)
    fun _ _ ↦ rfl).symm
  · have h1 : (p.1, q.2) ∈ π := by
      rw [show p.1 = q.1 from hpq]
      exact hq
    exact Prod.ext hpq (h.row_unique _ _ _ hp h1)
  · obtain ⟨j, hj⟩ := h.row i hi
    exact ⟨(i, j), hj, rfl⟩

/-- A sum over the columns is a sum over the pairs. -/
theorem sum_column (h : IsMatching E O π) {M : Type*} [AddCommMonoid M] (g : J → M) :
    ∑ j ∈ O, g j = ∑ p ∈ π, g p.2 := by
  refine (sum_nbij Prod.snd (fun p hp ↦ (h.mem p hp).2) (fun p hp q hq hpq ↦ ?_) (fun j hj ↦ ?_)
    fun _ _ ↦ rfl).symm
  · have h1 : (q.1, p.2) ∈ π := by
      rw [show p.2 = q.2 from hpq]
      exact hq
    exact Prod.ext (h.column_unique _ _ _ hp h1) hpq
  · obtain ⟨i, hi⟩ := h.column j hj
    exact ⟨(i, j), hi, rfl⟩

theorem card_eq (h : IsMatching E O π) : #π = #E := by
  have := h.sum_row fun _ ↦ 1
  simpa using this.symm

end IsMatching

/-- **The matchings with a given pair.** -/
theorem sum_matchings_filter {i : I} {j : J} (hi : i ∈ E) (hj : j ∈ O) :
    ∑ π ∈ matchings E O with (i, j) ∈ π, ∏ p ∈ π, U p.1 p.2 =
      U i j * matchingSum U (E.erase i) (O.erase j) := by
  rw [matchingSum, mul_sum]
  refine sum_nbij' (fun π ↦ π.erase (i, j)) (fun π ↦ insert (i, j) π) (fun π hπ ↦ ?_)
    (fun π hπ ↦ ?_) (fun π hπ ↦ ?_) (fun π hπ ↦ ?_) fun π hπ ↦ ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hπ
    exact mem_matchings.2 ((mem_matchings.1 h1).erase h2)
  · exact mem_filter.2 ⟨mem_matchings.2 ((mem_matchings.1 hπ).insert hi hj), mem_insert_self _ _⟩
  · exact insert_erase (mem_filter.1 hπ).2
  · refine erase_insert fun h ↦ ?_
    exact notMem_erase i E ((mem_matchings.1 hπ).mem _ h).1
  · exact (mul_prod_erase π (fun p ↦ U p.1 p.2) (mem_filter.1 hπ).2).symm

/-- **The sum over the pairs of the matchings.** -/
theorem sum_matchings_mul (g : I → J → ℝ) :
    ∑ π ∈ matchings E O, (∏ p ∈ π, U p.1 p.2) * ∑ p ∈ π, g p.1 p.2 =
      ∑ i ∈ E, ∑ j ∈ O, U i j * matchingSum U (E.erase i) (O.erase j) * g i j := by
  have h1 : ∀ π ∈ matchings E O, (∏ p ∈ π, U p.1 p.2) * ∑ p ∈ π, g p.1 p.2 =
      ∑ i ∈ E, ∑ j ∈ O, if (i, j) ∈ π then (∏ p ∈ π, U p.1 p.2) * g i j else 0 := fun π hπ ↦ by
    have h2 : (E ×ˢ O).filter (fun p ↦ p ∈ π) = π := by
      ext p
      rw [mem_filter, mem_product]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_matchings.1 hπ).mem p h, h⟩⟩
    have h3 : ∑ i ∈ E, ∑ j ∈ O, (if (i, j) ∈ π then (∏ p ∈ π, U p.1 p.2) * g i j else 0) =
        ∑ q ∈ E ×ˢ O, if q ∈ π then (∏ p ∈ π, U p.1 p.2) * g q.1 q.2 else 0 :=
      (sum_product E O fun q ↦ if q ∈ π then (∏ p ∈ π, U p.1 p.2) * g q.1 q.2 else 0).symm
    rw [h3, ← sum_filter, h2, mul_sum]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← sum_matchings_filter hi hj, sum_filter, sum_mul]
  exact sum_congr rfl fun π _ ↦ by split_ifs <;> simp

/-- **The expansion with respect to a row.** -/
theorem matchingSum_eq_row {i : I} (hi : i ∈ E) :
    matchingSum U E O = ∑ j ∈ O, U i j * matchingSum U (E.erase i) (O.erase j) := by
  have h1 : ∀ π ∈ matchings E O, (∏ p ∈ π, U p.1 p.2) =
      ∑ j ∈ O, if (i, j) ∈ π then ∏ p ∈ π, U p.1 p.2 else 0 := fun π hπ ↦ by
    have h := mem_matchings.1 hπ
    obtain ⟨j, hj⟩ := h.row i hi
    rw [sum_eq_single j (fun j' _ hj' ↦ ite_eq_right fun h2 ↦ hj' (h.row_unique _ _ _ h2 hj))
      fun h2 ↦ absurd (h.mem _ hj).2 h2, ite_eq_left hj]
  rw [matchingSum, sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun j hj ↦ by rw [← sum_matchings_filter hi hj, sum_filter]

/-- **The expansion with respect to a column.** -/
theorem matchingSum_eq_column {j : J} (hj : j ∈ O) :
    matchingSum U E O = ∑ i ∈ E, U i j * matchingSum U (E.erase i) (O.erase j) := by
  have h1 : ∀ π ∈ matchings E O, (∏ p ∈ π, U p.1 p.2) =
      ∑ i ∈ E, if (i, j) ∈ π then ∏ p ∈ π, U p.1 p.2 else 0 := fun π hπ ↦ by
    have h := mem_matchings.1 hπ
    obtain ⟨i, hi⟩ := h.column j hj
    rw [sum_eq_single i (fun i' _ hi' ↦ ite_eq_right fun h2 ↦ hi' (h.column_unique _ _ _ h2 hi))
      fun h2 ↦ absurd (h.mem _ hi).1 h2, ite_eq_left hi]
  rw [matchingSum, sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun i hi ↦ by rw [← sum_matchings_filter hi hj, sum_filter]

/-- **A new row and a new column**: they are matched with each other, or they replace a pair. -/
theorem matchingSum_insert {i : I} {j : J} (hi : i ∉ E) (hj : j ∉ O) :
    matchingSum U (insert i E) (insert j O) = U i j * matchingSum U E O +
      ∑ x ∈ E, ∑ y ∈ O, matchingSum U (E.erase x) (O.erase y) * (U i y * U x j) := by
  rw [matchingSum_eq_row (mem_insert_self i E), erase_insert hi, sum_insert hj, erase_insert hj,
    sum_comm]
  congr 1
  refine sum_congr rfl fun y hy ↦ ?_
  have h1 : (insert j O).erase y = insert j (O.erase y) :=
    erase_insert_of_ne fun h ↦ hj (h ▸ hy)
  have h2 : j ∉ O.erase y := fun h ↦ hj (mem_of_mem_erase h)
  rw [h1, matchingSum_eq_column (mem_insert_self j _), erase_insert h2, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

omit [DecidableEq I] [DecidableEq J] in
theorem matchingSum_nonneg (hU : ∀ i j, 0 ≤ U i j) : 0 ≤ matchingSum U E O :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hU _ _

theorem matchingSum_empty : matchingSum U ∅ ∅ = 1 := by
  have h1 : matchings (∅ : Finset I) (∅ : Finset J) = {∅} := by
    ext π
    rw [mem_matchings, mem_singleton]
    refine ⟨fun h ↦ eq_empty_of_forall_notMem fun p hp ↦ notMem_empty _ (h.mem p hp).1, ?_⟩
    rintro rfl
    constructor <;> simp
  rw [matchingSum, h1, sum_singleton, prod_empty]

theorem matchingSum_singleton (i : I) (j : J) : matchingSum U {i} {j} = U i j := by
  rw [matchingSum_eq_row (mem_singleton_self i), sum_singleton, erase_singleton, erase_singleton,
    matchingSum_empty, mul_one]

end LGT

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.TailBudget

/-!
# Column sums of a five-diagonal matrix beyond a site

Let `A` be a five-diagonal Z-matrix (`FiveZ`) of order `n + 1` whose columns are strictly
diagonally dominant, `∑ i, |A i j| < 2 A j j`. Then all column sums are positive (`FiveZ.columnZ`).
If `∑ i, |A i j| ≤ C`, the off-diagonal entries of column `j` have absolute values of sum at most
`C / 2`. Therefore, for `j < k`, the sum `beyond A k j = ∑ i ≥ k, |A i j|` over the rows from `k`
on, which does not contain the diagonal entry, is at most `C / 2`. For `j = k - 2` it consists of
the single entry `|A k j|`.

## Main results

* `ManyBody.InversePositive.FiveZ.columnZ`, `ManyBody.InversePositive.ColumnZ.exit_cost`,
  `ManyBody.InversePositive.FiveZ.exit_two`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {i j : Fin (n + 1)} {C : ℝ}

/-- A five-diagonal Z-matrix with strictly diagonally dominant columns has positive column sums. -/
theorem FiveZ.columnZ (ha : FiveZ A) (h : ∀ j, ∑ i, |A i j| < 2 * A j j) :
    ColumnZ A := by
  refine ⟨ha, fun j ↦ ?_⟩
  have hj : 0 < A j j := by
    linarith only [h j, sum_nonneg (s := univ) (f := fun i ↦ |A i j|) (fun _ _ ↦ abs_nonneg _)]
  have he : ∑ i, |A i j| + ∑ i, A i j = 2 * A j j := by
    rw [← sum_add_distrib, sum_eq_single j]
    · rw [abs_of_pos hj, two_mul]
    · exact fun i _ hi ↦ by rw [abs_of_nonpos (ha.off i j hi), neg_add_cancel]
    · simp
  linarith only [h j, he]

/-- If the absolute column sum is at most `C` and the column sum is positive, every off-diagonal
entry of the column has absolute value at most `C / 2`. -/
theorem ColumnZ.off_cost (ha : ColumnZ A) (h : ∑ i, |A i j| ≤ C) (hi : i ≠ j) :
    |A i j| ≤ C / 2 := by
  have he := single_le_sum (f := fun t ↦ |A t j| - A t j)
    (fun t _ ↦ sub_nonneg.mpr (le_abs_self _)) (mem_univ i)
  rw [sum_sub_distrib] at he
  rw [abs_of_nonpos (ha.off i j hi)] at he ⊢
  linarith only [he, h, ha.excess j]

/-- The sum over the rows from `k` on is at most the whole absolute column sum. -/
theorem beyond_le (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k j : Fin (n + 1)) :
    beyond A k j ≤ ∑ i, |A i j| :=
  sum_le_sum fun _ _ ↦ by split <;> first | exact le_rfl | exact abs_nonneg _

/-- If the absolute sum of column `j < k` is at most `C` and the column sum is positive, the
absolute sum over the rows from `k` on is at most `C / 2`. -/
theorem ColumnZ.exit_cost (ha : ColumnZ A) (h : ∑ i, |A i j| ≤ C) (hj : j < k) :
    beyond A k j ≤ C / 2 := by
  have he : 2 * beyond A k j ≤ (∑ i, |A i j|) - ∑ i, A i j := by
    rw [beyond, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    split_ifs with hi
    · rw [abs_of_nonpos (ha.off i j (hj.trans_le hi).ne')]
      linarith
    · rw [mul_zero]
      exact sub_nonneg.mpr (le_abs_self _)
  linarith only [he, h, ha.excess j]

/-- For `j = k - 2`, the only entry of column `j` in the rows from `k` on that can be nonzero is
`A k j`. -/
theorem FiveZ.exit_two (ha : FiveZ A) (hj : j.val + 2 = k.val) :
    beyond A k j = |A k j| := by
  rw [beyond, sum_eq_single k, ite_eq_left (le_refl _)]
  · intro i _ hi
    split_ifs
    · rw [ha.far i j (Or.inr (by omega)), abs_zero]
    · rfl
  · simp

end ManyBody.InversePositive

end

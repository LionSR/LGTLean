/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.TailBudget

/-!
# Column estimates at a cut

Strict column dominance makes every collection of off-diagonal
costs smaller than half the absolute column sum. For a jump across
two sites, only one entry of the column is used.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {i j : Fin (n + 1)} {C : ℝ}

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

theorem ColumnZ.off_cost (ha : ColumnZ A) (h : ∑ i, |A i j| ≤ C) (hi : i ≠ j) :
    |A i j| ≤ C / 2 := by
  have he := single_le_sum (f := fun t ↦ |A t j| - A t j)
    (fun t _ ↦ sub_nonneg.mpr (le_abs_self _)) (mem_univ i)
  rw [sum_sub_distrib] at he
  rw [abs_of_nonpos (ha.off i j hi)] at he ⊢
  linarith only [he, h, ha.excess j]

theorem beyond_le (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k j : Fin (n + 1)) :
    beyond A k j ≤ ∑ i, |A i j| :=
  sum_le_sum fun _ _ ↦ by split <;> first | exact le_rfl | exact abs_nonneg _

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

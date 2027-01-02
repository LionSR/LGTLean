/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.ColumnEstimate

/-!
# An energy comparison for nonsymmetric matrices

Diagonal dominance is imposed on the symmetric part. Symmetrizing
before taking absolute values retains cancellation between opposite
diagonals. No diagonalizability assumption is used.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {r : ℝ}

/-- Twice the off-diagonal magnitudes of the symmetric part. -/
def combined (A : Matrix ι ι ℝ) (i j : ι) := if i = j then 0 else |A i j + A j i|

omit [Fintype ι] in
theorem combined_symm (A : Matrix ι ι ℝ) (i j : ι) : combined A i j = combined A j i := by
  by_cases h : i = j
  · rw [h]
  · simp [combined, h, Ne.symm h, add_comm]

/-- The symmetric part has Gershgorin upper bound strictly below `-r`. -/
def NegativeEnergy (A : Matrix ι ι ℝ) (r : ℝ) :=
  ∀ i, 2 * (r + A i i) + ∑ j, combined A i j < 0

omit [Fintype ι] in
private theorem term (A : Matrix ι ι ℝ) (x : ι → ℝ) (i j : ι) :
    2 * (A i j * x j * x i + A j i * x i * x j) ≤
      (combined A i j * x i ^ 2 + combined A j i * x j ^ 2) +
        (if j = i then 4 * A i i * x i ^ 2 else 0) := by
  by_cases he : j = i
  · subst j
    simp only [combined, ite_true, zero_mul]
    exact le_of_eq (by ring)
  rw [combined_symm A j, combined, ite_eq_right (Ne.symm he), ite_eq_right he]
  rcases le_total 0 (A i j + A j i) with h | h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg h (sq_nonneg (x i - x j))]
  · rw [abs_of_nonpos h]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x i + x j))]

theorem NegativeEnergy.bound (h : NegativeEnergy A r) {x : ι → ℝ} (hx : x ≠ 0) :
    ∑ i, (A *ᵥ x) i * x i < -(r * ∑ i, x i ^ 2) := by
  have hu := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ term A x i j
  simp only [← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at hu
  rw [sum_comm (f := fun i j ↦ A j i * x i * x j),
    sum_comm (f := fun i j ↦ combined A j i * x j ^ 2)] at hu
  have hl : ∑ i, (2 * (r + A i i) + ∑ j, combined A i j) * x i ^ 2 < 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    exact sum_neg' (fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (h i).le (sq_nonneg _))
      ⟨k, mem_univ _, mul_neg_of_neg_of_pos (h k) (sq_pos_of_ne_zero hk)⟩
  simp only [add_mul, sum_add_distrib, mul_add, mul_assoc, ← mul_sum, sum_mul] at hl
  simp only [mul_assoc, ← mul_sum] at hu
  simp only [mulVec, dotProduct, sum_mul, mul_assoc]
  linarith only [hu, hl]

end ManyBody.InversePositive

end

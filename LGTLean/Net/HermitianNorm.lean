/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The operator norm of a Hermitian matrix and its column sums

The operator norm of a Hermitian matrix is at most the largest sum `Σ_x |A_xy|` of a column, since
it is the spectral radius and the largest row sum is a norm of the algebra of matrices.

This file mentions no gauge theory and belongs in QICLean.

## Main results

* `Matrix.IsHermitian.l2_opNorm_le_of_sum_norm_le`.
-/

open scoped NNReal ENNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

section Row

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

omit [DecidableEq n] in
private theorem spectralRadius_le_of_sum_norm_le [Nonempty n] {c : ℝ≥0}
    (h : ∀ x, ∑ y, ‖A x y‖ ≤ c) : spectralRadius ℂ A ≤ c := by
  classical
  refine (spectralRadius_le_eNorm (𝕜 := ℂ) A).trans (ENNReal.coe_le_coe.mpr ?_)
  rw [Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun x _ ↦ ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  exact h x

end Row

open scoped Matrix.Norms.L2Operator

/-- **The operator norm of a Hermitian matrix is at most its largest column sum.** -/
theorem IsHermitian.l2_opNorm_le_of_sum_norm_le (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, ∑ x, ‖A x y‖ ≤ c) : ‖A‖ ≤ c := by
  cases isEmpty_or_nonempty n
  · rw [Subsingleton.elim A 0, norm_zero]
    exact hc
  lift c to ℝ≥0 using hc
  have h1 := spectralRadius_le_of_sum_norm_le (A := A) (c := c) fun x ↦ by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ ↦ ?_) (h x)
    rw [← hA.apply x y, norm_star]
  rw [IsSelfAdjoint.spectralRadius_eq_nnNorm hA, ENNReal.coe_le_coe] at h1
  exact_mod_cast h1

end Matrix

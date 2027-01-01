/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.SpectralFlow.Decoder
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Joint test error from a direct sum of Hilbert space errors

Cauchy–Schwarz is applied before taking the sum over decoder outcomes.
There is no dimension factor for the residual system or for the code.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {Z I : Type} [Fintype Z] [DecidableEq Z] [Fintype I]
  {O : Matrix Z Z ℂ} {ε : ℝ} {x y : I → EuclideanSpace ℂ Z}

theorem test_sum (hO : ‖O‖ ≤ 1) (x y : I → EuclideanSpace ℂ Z) :
    ‖∑ i, ⟪x i, toEuclideanLin O (y i)⟫_ℂ‖ ≤
      Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt _ _ _))
  refine sum_le_sum fun i _ ↦ (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left ((Matrix.norm_toEuclideanLin_apply_le O (y i)).trans
    ((mul_le_mul_of_nonneg_right hO (norm_nonneg _)).trans_eq (one_mul _))) (norm_nonneg _)

theorem distortion (hO : ‖O‖ ≤ 1) (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (hy : ∑ i, ‖y i‖ ^ 2 = 1) (hε : 0 ≤ ε) (hd : ∑ i, ‖x i - y i‖ ^ 2 ≤ ε ^ 2) :
    ‖(∑ i, ⟪x i, toEuclideanLin O (x i)⟫_ℂ) - ∑ i, ⟪y i, toEuclideanLin O (y i)⟫_ℂ‖ ≤
      2 * ε := by
  have he := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq hε] at he
  have h1 := test_sum hO (fun i ↦ x i - y i) x
  have h2 := test_sum hO y (fun i ↦ x i - y i)
  rw [hx, Real.sqrt_one, mul_one] at h1
  rw [hy, Real.sqrt_one, one_mul] at h2
  simp only [map_sub, inner_sub_right, inner_sub_left, sum_sub_distrib] at h1 h2
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h1.trans he) (h2.trans he))

end ManyBody.Visibility.Dilation

end

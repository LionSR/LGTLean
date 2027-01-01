/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Pure-state probabilities in the Euclidean basis

These finite-system lemmas belong with measurement in QICLean once
the subspace and weight interfaces settle.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

variable {W : Submodule ℂ (EuclideanSpace ℂ n)} {H : Module.End ℂ (EuclideanSpace ℂ n)}

theorem pure_expectation (v : ℋ) (H : Module.End ℂ ℋ) :
    (toEuclideanLin.symm H * vecMulVec v.ofLp (star v.ofLp)).trace = ⟪v, H v⟫_ℂ := by
  rw [mul_vecMulVec, trace_vecMulVec]
  change ⟪v, toEuclideanLin (toEuclideanLin.symm H) v⟫_ℂ = _
  rw [LinearEquiv.apply_symm_apply]

theorem pure_trace (v : ℋ) (W : Submodule ℂ ℋ) :
    (W.starProjectionMatrix * vecMulVec v.ofLp (star v.ofLp)).trace =
      ⟪v, W.starProjection v⟫_ℂ := by
  rw [mul_vecMulVec, trace_vecMulVec]
  change ⟪v, toEuclideanLin W.starProjectionMatrix v⟫_ℂ = _
  rw [Submodule.toEuclideanLin_starProjectionMatrix, ContinuousLinearMap.coe_coe]

theorem pure_weight (v : ℋ) (W : Submodule ℂ ℋ) :
    (W.starProjectionMatrix * vecMulVec v.ofLp (star v.ofLp)).trace.re =
      ‖W.starProjection v‖ ^ 2 := by
  have h := W.starProjection_inner_eq_zero v _ (W.starProjection_apply_mem v)
  rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h
  rw [pure_trace, h, ← RCLike.ofReal_pow]
  rfl

end ManyBody.Syndrome

end

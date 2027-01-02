/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Expectations in a pure state

For a vector `v` of `ℂⁿ` let `|v⟩⟨v|` be the matrix `vecMulVec v (star v)`. This file records
three formulas, for a linear operator `H` and a subspace `W` with orthogonal projection `P_W`:

* `tr (H |v⟩⟨v|) = ⟪v, H v⟫`;
* `tr (P_W |v⟩⟨v|) = ⟪v, P_W v⟫`;
* `Re tr (P_W |v⟩⟨v|) = ‖P_W v‖ ^ 2`.

The vector need not be normalized. The matrix of `P_W` is `W.starProjectionMatrix`.

## Main results

* `ManyBody.Syndrome.pure_expectation`, `ManyBody.Syndrome.pure_trace`,
  `ManyBody.Syndrome.pure_weight`.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

variable {W : Submodule ℂ (EuclideanSpace ℂ n)} {H : Module.End ℂ (EuclideanSpace ℂ n)}

/-- `tr (H |v⟩⟨v|) = ⟪v, H v⟫` for every vector `v` and every linear operator `H` on `ℂⁿ`. -/
theorem pure_expectation (v : ℋ) (H : Module.End ℂ ℋ) :
    (toEuclideanLin.symm H * vecMulVec v.ofLp (star v.ofLp)).trace = ⟪v, H v⟫_ℂ := by
  rw [mul_vecMulVec, trace_vecMulVec]
  change ⟪v, toEuclideanLin (toEuclideanLin.symm H) v⟫_ℂ = _
  rw [LinearEquiv.apply_symm_apply]

/-- `tr (P_W |v⟩⟨v|) = ⟪v, P_W v⟫` for the orthogonal projection `P_W` onto a subspace `W`. -/
theorem pure_trace (v : ℋ) (W : Submodule ℂ ℋ) :
    (W.starProjectionMatrix * vecMulVec v.ofLp (star v.ofLp)).trace =
      ⟪v, W.starProjection v⟫_ℂ := by
  rw [mul_vecMulVec, trace_vecMulVec]
  change ⟪v, toEuclideanLin W.starProjectionMatrix v⟫_ℂ = _
  rw [Submodule.toEuclideanLin_starProjectionMatrix, ContinuousLinearMap.coe_coe]

/-- `Re tr (P_W |v⟩⟨v|) = ‖P_W v‖ ^ 2` for the orthogonal projection `P_W` onto a subspace `W`. -/
theorem pure_weight (v : ℋ) (W : Submodule ℂ ℋ) :
    (W.starProjectionMatrix * vecMulVec v.ofLp (star v.ofLp)).trace.re =
      ‖W.starProjection v‖ ^ 2 := by
  have h := W.starProjection_inner_eq_zero v _ (W.starProjection_apply_mem v)
  rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h
  rw [pure_trace, h, ← RCLike.ofReal_pow]
  rfl

end ManyBody.Syndrome

end

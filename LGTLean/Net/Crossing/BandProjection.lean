/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.HilbertSchmidt
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Entropy.VonNeumann.MaximallyMixedSubspace

/-!
# The projection onto an invariant subspace

Let `W` be a subspace of a finite-dimensional Hilbert space and `P_W` its orthogonal projection
(`W.starProjectionMatrix`). This file proves three facts, with `hs` the Hilbert–Schmidt norm:

* `hs P_W² = dim W`;
* if a matrix `U` and its adjoint map `W` into itself, then `U` commutes with `P_W`;
* if an orthogonal projection `Q` fixes the vector `x`, then `|⟨x, y⟩| ≤ ‖x‖ hs (Q P_W) ‖y‖` for
  all `y ∈ W`.

By the last one a bound on `hs (Q P_W)`, which refers to the whole subspace, controls the overlap
of `x` with each vector of `W`.

## Main results

* `ManyBody.Crossing.hs_band`, `ManyBody.Crossing.band_commute`,
  `ManyBody.Crossing.overlap_le_hs`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A B P Q R U V X Y : Matrix n n ℂ} {a b : ℝ}
  {W : Submodule ℂ (EuclideanSpace ℂ n)} {x y : EuclideanSpace ℂ n}

/-- The squared Hilbert–Schmidt norm of the projection onto `W` is the dimension of `W`. -/
theorem hs_band (W : Submodule ℂ (EuclideanSpace ℂ n)) :
    hs W.starProjectionMatrix ^ 2 = Module.finrank ℂ W := by
  have h := W.isStarProjection_starProjectionMatrix
  rw [hs_sq_trace, h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq,
    W.trace_starProjectionMatrix, Complex.natCast_re]

/-- The projection onto `W` fixes the vectors of `W`. -/
theorem band_fix (hy : y ∈ W) : toEuclideanLin W.starProjectionMatrix y = y := by
  rw [Submodule.toEuclideanLin_starProjectionMatrix]
  exact Submodule.starProjection_eq_self_iff.2 hy

private theorem band_mul (h : ∀ z ∈ W, toEuclideanLin U z ∈ W) :
    W.starProjectionMatrix * U * W.starProjectionMatrix = U * W.starProjectionMatrix := by
  apply toEuclideanLin.injective
  ext1 v
  simp only [toEuclideanLin_mul_apply]
  apply band_fix
  apply h
  rw [Submodule.toEuclideanLin_starProjectionMatrix]
  exact W.starProjection_apply_mem v

/-- If `U` and its adjoint map the subspace `W` into itself, the projection onto `W` commutes with
`U`. -/
theorem band_commute (h : ∀ z ∈ W, toEuclideanLin U z ∈ W)
    (h' : ∀ z ∈ W, toEuclideanLin (star U) z ∈ W) :
    Commute W.starProjectionMatrix U := by
  have e := congrArg star (band_mul h')
  rw [star_mul, star_mul, star_mul, star_star,
    W.isStarProjection_starProjectionMatrix.isSelfAdjoint.star_eq,
    ← Matrix.mul_assoc, band_mul h] at e
  exact e.symm

/-- Let `Q` be an orthogonal projection with `Q x = x`, and `y ∈ W`. Then
`|⟨x, y⟩| ≤ ‖x‖ hs (Q P_W) ‖y‖`. -/
theorem overlap_le_hs (hQ : IsStarProjection Q) (h : toEuclideanLin Q x = x) (hy : y ∈ W) :
    ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * (hs (Q * W.starProjectionMatrix) * ‖y‖) := by
  have he : ⟪x, toEuclideanLin (Q * W.starProjectionMatrix) y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [toEuclideanLin_mul_apply, band_fix hy, ← hQ.isSelfAdjoint.star_eq,
      star_eq_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, h]
  rw [← he]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (l2_opNorm_mulVec _ y).trans (mul_le_mul_of_nonneg_right (op_le_hs _) (norm_nonneg _))

end ManyBody.Crossing

end

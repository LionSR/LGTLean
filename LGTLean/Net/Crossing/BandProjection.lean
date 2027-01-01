/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.HilbertSchmidt
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Entropy.VonNeumann.MaximallyMixedSubspace

/-!
# Testing an invariant subspace

If a matrix and its adjoint preserve a subspace, the matrix commutes
with its projection. This lets us estimate the rejected weight summed
over a basis, without choosing a preferred vector inside the band.

This belongs with the finite-dimensional subspace tools in QICLean.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A B P Q R U V X Y : Matrix n n ℂ} {a b : ℝ}
  {W : Submodule ℂ (EuclideanSpace ℂ n)} {x y : EuclideanSpace ℂ n}

theorem hs_band (W : Submodule ℂ (EuclideanSpace ℂ n)) :
    hs W.starProjectionMatrix ^ 2 = Module.finrank ℂ W := by
  have h := W.isStarProjection_starProjectionMatrix
  rw [hs_sq_trace, h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq,
    W.trace_starProjectionMatrix, Complex.natCast_re]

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

theorem band_commute (h : ∀ z ∈ W, toEuclideanLin U z ∈ W)
    (h' : ∀ z ∈ W, toEuclideanLin (star U) z ∈ W) :
    Commute W.starProjectionMatrix U := by
  have e := congrArg star (band_mul h')
  rw [star_mul, star_mul, star_mul, star_star,
    W.isStarProjection_starProjectionMatrix.isSelfAdjoint.star_eq,
    ← Matrix.mul_assoc, band_mul h] at e
  exact e.symm

/-- A projection fixing the trial state controls every overlap with the band.
The estimate also holds if the trial state belongs to an arbitrary fixed subspace. -/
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

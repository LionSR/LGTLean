/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BandProjection
import QICLean.ManyBody.Hamiltonian.GaussianFilterLocality

/-!
# Transporting a crossing relation and its invariant subspace

A symmetry commuting with a Hermitian matrix preserves every eigenspace.
Conjugating both symmetries by a unitary preserves their commutation
phase and carries the whole invariant subspace with them.

This belongs with the finite-dimensional subspace tools in QICLean.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A B P Q R U V X Y : Matrix n n ℂ} {a b : ℝ}
  {W : Submodule ℂ (EuclideanSpace ℂ n)} {H : Matrix n n ℂ} {e : ℝ}

private theorem mem_transported (hu : U ∈ unitary (Matrix n n ℂ))
    (h : (groundSpace H e).map (toEuclideanLin U) = W) (hc : Commute H A) :
    ∀ z ∈ W, toEuclideanLin (U * A * star U) z ∈ W := by
  rw [← h]
  rintro _ ⟨z, hz, rfl⟩
  rw [toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply (star U) U,
    Unitary.star_mul_self_of_mem hu, show toEuclideanLin 1 z = z from
      WithLp.ofLp_injective 2 (one_mulVec _), toEuclideanLin_mul_apply]
  exact Submodule.mem_map_of_mem (mem_groundSpace_apply_of_commute hc hz)

theorem band_commute_transport (hu : U ∈ unitary (Matrix n n ℂ))
    (h : (groundSpace H e).map (toEuclideanLin U) = W)
    (hH : H.IsHermitian) (hc : Commute H A) :
    Commute W.starProjectionMatrix (U * A * star U) := by
  refine band_commute (mem_transported hu h hc) ?_
  have hc' := commute_star_star.2 hc
  rw [star_eq_conjTranspose H, hH.eq] at hc'
  rw [star_mul, star_mul, star_star, ← Matrix.mul_assoc]
  exact mem_transported hu h hc'

theorem phase_transport (hu : U ∈ unitary (Matrix n n ℂ)) {z : ℂ}
    (h : A * B = z • (B * A)) :
    U * A * star U * (U * B * star U) = z • (U * B * star U * (U * A * star U)) := by
  have he (Y Z : Matrix n n ℂ) :
      U * Y * star U * (U * Z * star U) = U * (Y * Z) * star U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (star U) U,
      Unitary.star_mul_self_of_mem hu, Matrix.mul_one, Matrix.mul_assoc U]
  rw [he, he, h, Matrix.mul_smul, Matrix.smul_mul]

end ManyBody.Crossing

end

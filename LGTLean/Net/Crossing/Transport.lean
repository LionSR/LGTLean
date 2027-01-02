/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BandProjection
import QICLean.ManyBody.Hamiltonian.GaussianFilterLocality

/-!
# Symmetries of an eigenspace under a unitary change of basis

Let `H` be a Hermitian matrix, `E` its eigenspace at a real number `e`
(`ManyBody.groundSpace H e`), and `U` a unitary mapping `E` onto a subspace `W`. If `A` commutes
with `H`, then `U A U*` commutes with the projection onto `W`; `A` need not be unitary. If
`A B = z B A`, the conjugated matrices satisfy the same relation.

This transfers a pair of symmetries with a commutation phase from an exactly solvable Hamiltonian
to a subspace obtained from its ground space by a unitary, such as a quasi-adiabatic evolution.

## Main results

* `ManyBody.Crossing.band_commute_transport`, `ManyBody.Crossing.phase_transport`.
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

/-- Let `H` be Hermitian, `A` commute with `H`, and the unitary `U` map the eigenspace of `H` at
`e` onto `W`. Then the projection onto `W` commutes with `U A U*`. -/
theorem band_commute_transport (hu : U ∈ unitary (Matrix n n ℂ))
    (h : (groundSpace H e).map (toEuclideanLin U) = W)
    (hH : H.IsHermitian) (hc : Commute H A) :
    Commute W.starProjectionMatrix (U * A * star U) := by
  refine band_commute (mem_transported hu h hc) ?_
  have hc' := commute_star_star.2 hc
  rw [star_eq_conjTranspose H, hH.eq] at hc'
  rw [star_mul, star_mul, star_star, ← Matrix.mul_assoc]
  exact mem_transported hu h hc'

/-- If `A B = z B A` and `U` is unitary, then `(U A U*) (U B U*) = z (U B U*) (U A U*)`. -/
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

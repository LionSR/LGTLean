/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Blocks

/-!
# Operators on one factor of a tensor product, slice by slice

Let `e : T × R ≃ Z` identify the basis of a space `ℂ^Z` with pairs, so that `ℂ^Z = ℂ^T ⊗ ℂ^R`. The
space `ℂ^T` is the system and `ℂ^R` the environment. For `r : R` the slice `slice e z r` of a
vector `z` is the vector `i ↦ z(e(i, r))` of `ℂ^T`. The map

    extend e : O ↦ O ⊗ 1

is a unital star algebra homomorphism from the matrices on `T` to the matrices on `Z`; it acts on
each slice separately, `slice (O ⊗ 1) z r = O (slice z r)`. As a vector is determined by its
slices, an identity `O z = O' z` between operators of the system can be checked on slices.

## Main definitions

* `ManyBody.ThreeRegions.idle`: the homomorphism `O ↦ O ⊗ 1` into the matrices on `T × R`.
* `ManyBody.ThreeRegions.extend`: the same after the identification `e`.

## Main results

* `ManyBody.ThreeRegions.slice_extend`, `ManyBody.ThreeRegions.slice_inj`.
-/

open Finset Matrix ManyBody.Visibility.Dilation
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {T R Z J : Type} [Fintype T] [Fintype R] [Fintype Z] [Fintype J]
  [DecidableEq T] [DecidableEq R] [DecidableEq Z] [DecidableEq J]
  {X : Matrix Z J ℂ} {e : T × R ≃ Z} {O : Matrix T T ℂ} {z : EuclideanSpace ℂ Z}

open scoped Kronecker

/-- The unital star algebra homomorphism `A ↦ A ⊗ 1` from the matrices on `T` to those on `T ×
R`. -/
def idle (T R : Type) [Fintype T] [Fintype R] [DecidableEq T] [DecidableEq R] :
    Matrix T T ℂ →⋆ₐ[ℂ] Matrix (T × R) (T × R) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix R R ℂ)
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker A B _
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_kronecker, one_kronecker_one]
  map_star' A := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one]

/-- The unital star algebra homomorphism `O ↦ O ⊗ 1` followed by the identification
`e : T × R ≃ Z` of the bases. -/
def extend (e : T × R ≃ Z) : Matrix T T ℂ →⋆ₐ[ℂ] Matrix Z Z ℂ :=
  (reindexStarAlgEquiv ℂ ℂ e).toStarAlgHom.comp (idle T R)

/-- The matrix entry of `O ⊗ 1` at `i, j` is that of `O` at the system components if the
environment components agree, and `0` otherwise. -/
theorem extend_apply (e : T × R ≃ Z) (O : Matrix T T ℂ) (i j : Z) :
    extend e O i j = if (e.symm i).2 = (e.symm j).2 then
      O (e.symm i).1 (e.symm j).1 else 0 := by
  change O _ _ * (1 : Matrix R R ℂ) (e.symm i).2 (e.symm j).2 = _
  rw [Matrix.one_apply]
  split <;> simp

/-- The operator `O ⊗ 1` acts on every slice by `O`. -/
theorem slice_extend (e : T × R ≃ Z) (O : Matrix T T ℂ) (z : EuclideanSpace ℂ Z) (r : R) :
    slice e (toEuclideanLin (extend e O) z) r = toEuclideanLin O (slice e z r) := by
  ext i
  change ∑ j, extend e O (e (i, r)) j * z j = ∑ j, O i j * z (e (j, r))
  rw [split_sum e]
  simp [extend_apply, ite_mul]

omit [Fintype T] [Fintype R] [Fintype Z] [DecidableEq T] [DecidableEq R] [DecidableEq Z] in
/-- Two vectors with the same slices are equal. -/
theorem slice_inj {u v : EuclideanSpace ℂ Z} (e : T × R ≃ Z)
    (h : ∀ r, slice e u r = slice e v r) : u = v := by
  ext i
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  exact congrArg (fun x : EuclideanSpace ℂ T ↦ x j) (h r)

end ManyBody.ThreeRegions

end

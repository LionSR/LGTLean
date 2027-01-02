/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Environment
import LGTLean.Net.ThreeRegions.Witness

/-!
# Carrying the path identities through a unitary and an environment

Let `p = (U₁, U₂, Q)` consist of two unitaries and an orthogonal projection
(`ManyBody.ThreeRegions.Paths`), and call `p` valid at a vector `z` if `Q z = z`, `U₂ z = U₁ z`
and `Q U₁ z = 0`. A unital star homomorphism `f` of matrix algebras takes `p` to such a triple
`p.map f`. This file shows that validity is preserved in two cases.

* Environment: if `p` is valid at every slice of a vector `z` of `ℂ^T ⊗ ℂ^R`, then `p ⊗ 1` is
  valid at `z`.
* Change of coordinates: if `W` is a unitary matrix, possibly between spaces with different index
  types, and `p` is valid at `z`, then `W* p W` is valid at `W* z`.

Together they express measurements on the output of a unitary circuit, a part of which is
discarded, as measurements on its input.

## Main definitions

* `ManyBody.ThreeRegions.pull`: the homomorphism `A ↦ W* A W`.
* `ManyBody.ThreeRegions.Paths.map`: the image of the triple under a star homomorphism.

## Main results

* `ManyBody.ThreeRegions.Paths.Valid.extend`, `ManyBody.ThreeRegions.Paths.Valid.pullback`.
-/

open Finset Matrix QuantumCircuit ManyBody.Visibility ManyBody.Visibility.Dilation
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {T R Z J : Type} [Fintype T] [Fintype R] [Fintype Z] [Fintype J]
  [DecidableEq T] [DecidableEq R] [DecidableEq Z] [DecidableEq J]
  {X : Matrix Z J ℂ} {e : T × R ≃ Z} {O : Matrix T T ℂ} {z : EuclideanSpace ℂ Z}

/-- The unital star algebra homomorphism `A ↦ U* A U`, for a matrix `U` with rows `Z` and columns
`J` such that `U* U = 1` and `U U* = 1`. -/
def pull (U : Matrix Z J ℂ) (h : Uᴴ * U = 1) (k : U * Uᴴ = 1) :
    Matrix Z Z ℂ →⋆ₐ[ℂ] Matrix J J ℂ where
  toFun A := Uᴴ * A * U
  map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_one' := by rw [Matrix.mul_one, h]
  map_mul' A B := by
    rw [Matrix.mul_assoc _ U, Matrix.mul_assoc _ _ U, ← Matrix.mul_assoc U,
      ← Matrix.mul_assoc U, k, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h]
  map_star' A := by
    simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]

/-- `(X* A X) (X* z) = X* (A z)` for a unitary matrix `X`. -/
theorem intertwine (h : Xᴴ * X = 1) (k : X * Xᴴ = 1) (A : Matrix Z Z ℂ)
    (z : EuclideanSpace ℂ Z) :
    toEuclideanLin (pull X h k A) (toEuclideanLin Xᴴ z) =
      toEuclideanLin Xᴴ (toEuclideanLin A z) := by
  change toEuclideanLin (Xᴴ * A * X) (toEuclideanLin Xᴴ z) = _
  rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, k, Matrix.mul_one,
    toEuclideanLin_mul_apply]

/-- The image of the two unitaries and the projection under a unital star algebra homomorphism. -/
def Paths.map (p : Paths T) (f : Matrix T T ℂ →⋆ₐ[ℂ] Matrix Z Z ℂ) : Paths Z where
  first := f p.first
  second := f p.second
  check := f p.check
  left := Unitary.map_mem f p.left
  right := Unitary.map_mem f p.right
  measurement := p.measurement.map f

/-- If the three identities of `Paths.Valid` hold for `p` at `z` and `X` is unitary, they hold for
`X* p X` at `X* z`. -/
theorem Paths.Valid.pullback {p : Paths Z} (hv : p.Valid z)
    (h : Xᴴ * X = 1) (k : X * Xᴴ = 1) :
    (p.map (pull X h k)).Valid (toEuclideanLin Xᴴ z) := by
  constructor <;> simp only [Paths.map, intertwine, hv.accepts, hv.routes, hv.rejects, map_zero]

/-- If the three identities hold for `p` at every slice of `z`, they hold for `p ⊗ 1` at `z`. -/
theorem Paths.Valid.extend {p : Paths T} (hv : ∀ r, p.Valid (slice e z r)) :
    (p.map (ThreeRegions.extend e)).Valid z := by
  constructor
  · exact slice_inj e fun r ↦ (slice_extend ..).trans (hv r).accepts
  · exact slice_inj e fun r ↦ by
      simp only [Paths.map, slice_extend, (hv r).routes]
  · exact slice_inj e fun r ↦ by
      simp only [Paths.map, slice_extend, (hv r).rejects]
      rfl

/-- If a property `P` of the four operators of `Paths.Controls` is carried by `f` into a property
`Q`, then `p.map f` has the property `Q`. -/
theorem Paths.map_controls {p : Paths T} {P : Matrix T T ℂ → Prop} {Q : Matrix Z Z ℂ → Prop}
    (h : p.Controls P) (f : Matrix T T ℂ →⋆ₐ[ℂ] Matrix Z Z ℂ) (hk : ∀ A, P A → Q (f A)) :
    (p.map f).Controls Q := by
  obtain ⟨hl, hr, hm, ho⟩ := h
  exact ⟨hk _ hl, hk _ hr, hk _ hm, by simpa only [map_mul, Paths.map] using hk _ ho⟩

end ManyBody.ThreeRegions

end

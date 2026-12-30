/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Environment
import LGTLean.Net.ThreeRegions.Witness

/-!
# Transporting path identities through a dilation

A unital star homomorphism preserves the two unitary paths and their
measurement. Intertwining on vectors transports the three identities.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Visibility ManyBody.Visibility.Dilation
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {T R Z J : Type} [Fintype T] [Fintype R] [Fintype Z] [Fintype J]
  [DecidableEq T] [DecidableEq R] [DecidableEq Z] [DecidableEq J]
  {X : Matrix Z J ℂ} {e : T × R ≃ Z} {O : Matrix T T ℂ} {z : EuclideanSpace ℂ Z}

/-- Change coordinates through a rectangular two-sided unitary. -/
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

theorem intertwine (h : Xᴴ * X = 1) (k : X * Xᴴ = 1) (A : Matrix Z Z ℂ)
    (z : EuclideanSpace ℂ Z) :
    toEuclideanLin (pull X h k A) (toEuclideanLin Xᴴ z) =
      toEuclideanLin Xᴴ (toEuclideanLin A z) := by
  change toEuclideanLin (Xᴴ * A * X) (toEuclideanLin Xᴴ z) = _
  rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, k, Matrix.mul_one,
    toEuclideanLin_mul_apply]

/-- Transport both routes and the separating measurement together. -/
def Paths.map (p : Paths T) (f : Matrix T T ℂ →⋆ₐ[ℂ] Matrix Z Z ℂ) : Paths Z where
  first := f p.first
  second := f p.second
  check := f p.check
  left := Unitary.map_mem f p.left
  right := Unitary.map_mem f p.right
  measurement := p.measurement.map f

theorem Paths.Valid.pullback {p : Paths Z} (hv : p.Valid z)
    (h : Xᴴ * X = 1) (k : X * Xᴴ = 1) :
    (p.map (pull X h k)).Valid (toEuclideanLin Xᴴ z) := by
  constructor <;> simp only [Paths.map, intertwine, hv.accepts, hv.routes, hv.rejects, map_zero]

theorem Paths.Valid.extend {p : Paths T} (hv : ∀ r, p.Valid (slice e z r)) :
    (p.map (ThreeRegions.extend e)).Valid z := by
  constructor
  · exact slice_inj e fun r ↦ (slice_extend ..).trans (hv r).accepts
  · exact slice_inj e fun r ↦ by
      simp only [Paths.map, slice_extend, (hv r).routes]
  · exact slice_inj e fun r ↦ by
      simp only [Paths.map, slice_extend, (hv r).rejects]
      rfl

theorem Paths.map_controls {p : Paths T} {P : Matrix T T ℂ → Prop} {Q : Matrix Z Z ℂ → Prop}
    (h : p.Controls P) (f : Matrix T T ℂ →⋆ₐ[ℂ] Matrix Z Z ℂ) (hk : ∀ A, P A → Q (f A)) :
    (p.map f).Controls Q := by
  obtain ⟨hl, hr, hm, ho⟩ := h
  exact ⟨hk _ hl, hk _ hr, hk _ hm, by simpa only [map_mul, Paths.map] using hk _ ho⟩

end ManyBody.ThreeRegions

end

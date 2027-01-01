/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Conjugation by units and matrices of operators

Gauge transformations act on observables by conjugation with units of the algebra of
observables, and the link variable of a lattice gauge theory is a matrix whose entries are
operators. This file collects what the gauge layer needs about both, for an algebra `A` over a
commutative ring `𝕜` that need not be commutative.

## Main definitions

* `LGT.conjAlgEquiv` — conjugation `a ↦ u a u⁻¹` by a unit, as an algebra automorphism.
* `LGT.liftMatrix` — a matrix of scalars as a matrix of operators.

## Main results

* `LGT.conjAlgEquiv_mul` — conjugation by a product is the composition of the conjugations.
* `LGT.conjAlgEquiv_apply_of_commute` — conjugation fixes what commutes with the unit.
* `LGT.trace_liftMatrix_mul_comm` — the trace of a product with a matrix of scalars is
  cyclic, although the entries of the other factor do not commute.
* `MonoidHom.commute_noncommPiCoprod_apply` — an element commuting with the factors of a product
  of commuting homomorphisms commutes with the product.
-/

open Matrix

namespace LGT

section Conj

variable (𝕜 : Type*) {A B : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A] [Semiring B]
  [Algebra 𝕜 B]

/-- Conjugation `a ↦ u a u⁻¹` by a unit `u`, as an algebra automorphism. -/
def conjAlgEquiv (u : Aˣ) : A ≃ₐ[𝕜] A where
  toFun a := u * a * ↑u⁻¹
  invFun a := ↑u⁻¹ * a * u
  left_inv a := by simp [mul_assoc]
  right_inv a := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_add' a b := by simp [mul_add, add_mul]
  map_smul' r a := by simp

variable {𝕜}

@[simp]
theorem conjAlgEquiv_apply (u : Aˣ) (a : A) : conjAlgEquiv 𝕜 u a = u * a * ↑u⁻¹ :=
  rfl

@[simp]
theorem conjAlgEquiv_one : conjAlgEquiv 𝕜 (1 : Aˣ) = AlgEquiv.refl := by
  ext a
  simp

theorem conjAlgEquiv_mul (u v : Aˣ) (a : A) :
    conjAlgEquiv 𝕜 (u * v) a = conjAlgEquiv 𝕜 u (conjAlgEquiv 𝕜 v a) := by
  simp [mul_assoc]

/-- Conjugation by a unit fixes the elements that commute with it. -/
theorem conjAlgEquiv_apply_of_commute {u : Aˣ} {a : A} (h : Commute (u : A) a) :
    conjAlgEquiv 𝕜 u a = a := by
  rw [conjAlgEquiv_apply, h.eq, mul_assoc, Units.mul_inv, mul_one]

/-- Conjugation by `u` sends `a` to `b` when `u a = b u`. -/
theorem conjAlgEquiv_eq_of_mul_eq {u : Aˣ} {a b : A} (h : (u : A) * a = b * u) :
    conjAlgEquiv 𝕜 u a = b := by
  rw [conjAlgEquiv_apply, h, mul_assoc, Units.mul_inv, mul_one]

/-- An element fixed by conjugation with a unit commutes with it. -/
theorem commute_of_conjAlgEquiv_apply_eq {u : Aˣ} {a : A} (h : conjAlgEquiv 𝕜 u a = a) :
    Commute (u : A) a := by
  have := congrArg (· * (u : A)) h
  simpa [mul_assoc, Commute, SemiconjBy] using this

/-- An algebra homomorphism carries conjugation by `u` to conjugation by the image of `u`. -/
theorem map_conjAlgEquiv (φ : A →ₐ[𝕜] B) (u : Aˣ) (a : A) :
    φ (conjAlgEquiv 𝕜 u a) = conjAlgEquiv 𝕜 (Units.map (φ : A →* B) u) (φ a) := by
  simp only [conjAlgEquiv_apply, map_mul, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass]

end Conj

section LiftMatrix

variable {𝕜 : Type*} (A : Type*) {B : Type*} {n : Type*} [CommSemiring 𝕜] [Semiring A]
  [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B] [Fintype n] [DecidableEq n]

/-- A matrix of scalars as a matrix with entries in the algebra `A`. -/
def liftMatrix : Matrix n n 𝕜 →+* Matrix n n A :=
  (algebraMap 𝕜 A).mapMatrix

variable {A}

@[simp]
theorem liftMatrix_apply (M : Matrix n n 𝕜) (i j : n) :
    liftMatrix A M i j = algebraMap 𝕜 A (M i j) :=
  rfl

/-- An algebra homomorphism, applied entrywise, fixes matrices of scalars. -/
@[simp]
theorem mapMatrix_liftMatrix (φ : A →ₐ[𝕜] B) (M : Matrix n n 𝕜) :
    φ.mapMatrix (liftMatrix A M) = liftMatrix B M := by
  ext i j
  simp

@[simp]
theorem mapMatrix_equiv_liftMatrix (φ : A ≃ₐ[𝕜] B) (M : Matrix n n 𝕜) :
    φ.mapMatrix (liftMatrix A M) = liftMatrix B M := by
  ext i j
  simp

/-- An algebra homomorphism, applied entrywise to a row vector of operators, commutes with the
multiplication by a matrix of scalars. -/
theorem comp_vecMul_liftMatrix {F : Type*} [FunLike F A B] [AlgHomClass F 𝕜 A B] (φ : F)
    (v : n → A) (M : Matrix n n 𝕜) : φ ∘ (v ᵥ* liftMatrix A M) = (φ ∘ v) ᵥ* liftMatrix B M := by
  funext j
  simp [Matrix.vecMul, dotProduct, map_sum, AlgHomClass.commutes]

/-- The trace of a product with a matrix of scalars is cyclic. -/
theorem trace_liftMatrix_mul_comm (M : Matrix n n 𝕜) (X : Matrix n n A) :
    (liftMatrix A M * X).trace = (X * liftMatrix A M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, liftMatrix_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Algebra.commutes _ _

/-- Conjugating a matrix of operators by an invertible matrix of scalars preserves its trace. -/
theorem trace_liftMatrix_mul_mul {M N : Matrix n n 𝕜} (h : N * M = 1) (X : Matrix n n A) :
    (liftMatrix A M * X * liftMatrix A N).trace = X.trace := by
  rw [Matrix.mul_assoc, trace_liftMatrix_mul_comm, Matrix.mul_assoc, ← map_mul, h, map_one,
    Matrix.mul_one]

end LiftMatrix

/-- The entries of a product of matrices with entries in a subalgebra lie in the subalgebra. -/
theorem _root_.Subalgebra.matrix_mul_apply_mem {𝕜 A n : Type*} [CommSemiring 𝕜] [Semiring A]
    [Algebra 𝕜 A] [Fintype n] {B : Subalgebra 𝕜 A} {M N : Matrix n n A}
    (hM : ∀ i j, M i j ∈ B) (hN : ∀ i j, N i j ∈ B) (i j : n) : (M * N) i j ∈ B := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ ↦ mul_mem (hM i k) (hN k j)

end LGT

namespace MonoidHom

variable {M : Type*} [Monoid M] {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, Monoid (N i)]
  (ϕ : ∀ i : ι, N i →* M) {hcomm : Pairwise fun i j ↦ ∀ x y, Commute (ϕ i x) (ϕ j y)}

/-- An element commuting with the factors of a product of commuting homomorphisms commutes with
the product. Unlike `MonoidHom.commute_noncommPiCoprod`, commutation is required only with the
factors that occur. -/
theorem commute_noncommPiCoprod_apply (y : ∀ i, N i) (z : M) (h : ∀ i, Commute z (ϕ i (y i))) :
    Commute z (noncommPiCoprod ϕ hcomm y) := by
  dsimp only [MonoidHom.noncommPiCoprod, MonoidHom.coe_mk, OneHom.coe_mk]
  apply Finset.noncommProd_induction
  · exact fun x y ↦ Commute.mul_right
  · exact Commute.one_right _
  · exact fun x _ ↦ h x

end MonoidHom

namespace LGT

namespace RepFunctions

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The defining representation of `U(N)`, for `N` the cardinality of `n`. -/
def unitaryHom : Matrix.unitaryGroup n ℂ →* Matrix n n ℂ :=
  (Matrix.unitaryGroup n ℂ).subtype

/-- The defining representation of `SU(N)`, for `N` the cardinality of `n`. -/
def specialUnitaryHom : Matrix.specialUnitaryGroup n ℂ →* Matrix n n ℂ :=
  (Matrix.specialUnitaryGroup n ℂ).subtype

end RepFunctions

/-- The defining representation of `SU(2)` on `ℂ²`. -/
def doublet : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype

theorem det_doublet (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) : (doublet g).det = 1 :=
  g.property.2

end LGT

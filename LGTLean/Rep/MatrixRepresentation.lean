/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Basic

/-!
# The representation on column vectors of a matrix representation

A homomorphism `D : G →* Matrix n n R` makes `G` act on the column vectors `n → R` by
`v ↦ D(g) v`. This file names that representation once, as the composite of `D` with the algebra
isomorphism `Matrix.toLinAlgEquiv'` between square matrices and endomorphisms of `n → R`, the
same term QICLean and TNLean write inline. The irreducible representations `D_J` of the finite
Fourier transform, of the representation basis of a link and of gauge-invariant matrix product
states are all of this form.

The statement mentions no gauge theory. It lives in this layer only until it moves to QICLean
(`QICLean/Representation/`), together with the orthogonality and unitarization of the finite
Fourier transform (`docs/plan.md`, section 5.3).

## Main definitions

* `Matrix.mulVecRepresentation` — the representation `g ↦ (v ↦ D(g) v)` of `G` on `n → R`.

## Main results

* `Matrix.mulVecRepresentation_apply` — `mulVecRepresentation D g v = D g *ᵥ v`.
* `Matrix.sum_smul_sum_smul` — the same action on families of vectors of any module composes.
* `MonoidHom.map_inv_eq_star`, `Matrix.map_inv_apply_eq_star` — `D(g⁻¹) = D(g)†` when `D(g)` is
  unitary.
* `Matrix.trace_map_conj`, `Matrix.trace_map_inv` — the trace is a class function, and
  `tr D(g⁻¹) = (tr D(g))*` when `D(g)` is unitary.
-/

/-- `D(g⁻¹) = D(g)*` when `D(g)` is unitary, for a homomorphism of a group into a monoid with
involution. -/
theorem MonoidHom.map_inv_eq_star {G R : Type*} [Group G] [Monoid R] [StarMul R] (D : G →* R)
    {g : G} (h : D g ∈ unitary R) : D g⁻¹ = star (D g) :=
  left_inv_eq_right_inv (a := D g) (by rw [← map_mul, inv_mul_cancel, map_one])
    (Unitary.mul_star_self_of_mem h)

namespace Matrix

variable {R G n : Type*} [CommSemiring R] [Monoid G] [Fintype n] [DecidableEq n]

/-- The representation `g ↦ (v ↦ D(g) v)` of `G` on the column vectors `n → R` given by a
homomorphism `D` into the `n × n` matrices. -/
noncomputable def mulVecRepresentation (D : G →* Matrix n n R) : Representation R G (n → R) :=
  (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)).toMonoidHom.comp D

/-- `mulVecRepresentation D g` acts by `v ↦ D(g) v`. -/
@[simp]
theorem mulVecRepresentation_apply (D : G →* Matrix n n R) (g : G) (v : n → R) :
    mulVecRepresentation D g v = D g *ᵥ v :=
  rfl

/-- The matrix elements of `D(g⁻¹) = D(g)†`, when `D(g)` is unitary. -/
theorem map_inv_apply_eq_star {G R : Type*} [Group G] [CommRing R] [StarRing R]
    (D : G →* Matrix n n R) {g : G} (h : D g ∈ unitaryGroup n R) (a b : n) :
    D g⁻¹ b a = star (D g a b) := by
  rw [D.map_inv_eq_star h, star_apply]

/-- The trace of a matrix representation is a class function. -/
theorem trace_map_conj {G : Type*} [Group G] (D : G →* Matrix n n R) (a g : G) :
    (D (a * g * a⁻¹)).trace = (D g).trace := by
  rw [map_mul, map_mul, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Where `D(g)` is unitary, `tr D(g⁻¹) = (tr D(g))*`. -/
theorem trace_map_inv {G R : Type*} [Group G] [CommRing R] [StarRing R] (D : G →* Matrix n n R)
    {g : G} (hD : D g ∈ unitary (Matrix n n R)) : (D g⁻¹).trace = star (D g).trace := by
  rw [D.map_inv_eq_star hD, star_eq_conjTranspose, trace_conjTranspose]

/-- Two matrix-weighted sums compose to the sum weighted by the product matrix: acting with `C`
and then with `B` on a family `F` of vectors is acting with `B C`. -/
theorem sum_smul_sum_smul {R M l m n : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Fintype m] [Fintype n] (B : Matrix l m R) (C : Matrix m n R) (F : n → M) (i : l) :
    ∑ j, B i j • ∑ k, C j k • F k = ∑ k, (B * C) i k • F k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

end Matrix

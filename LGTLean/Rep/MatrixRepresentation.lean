/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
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
-/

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

end Matrix

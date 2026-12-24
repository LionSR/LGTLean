/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Characters of matrix representations of a group

For a homomorphism `D` from a group to the matrices, the trace `tr D(g)` is a class function
(`Matrix.trace_map_conj`). Where `D(g)` is unitary, `D(g⁻¹) = D(g)†` (`MonoidHom.map_inv_eq_star`)
and `tr D(g⁻¹) = (tr D(g))*` (`Matrix.trace_map_inv`).

This file mentions no gauge theory and belongs in QICLean. It moves there together with
`ManyBody.LocalNet`.
-/

variable {G : Type*} [Group G]

/-- Where a homomorphism takes a unitary value, the value at the inverse is the adjoint. -/
theorem MonoidHom.map_inv_eq_star {R : Type*} [Monoid R] [StarMul R] (D : G →* R) {g : G}
    (hD : D g ∈ unitary R) : D g⁻¹ = star (D g) :=
  left_inv_eq_right_inv (by rw [← map_mul, inv_mul_cancel, map_one])
    (Unitary.mul_star_self_of_mem hD)

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (D : G →* Matrix n n R)

/-- The character is a class function. -/
theorem trace_map_conj (a g : G) : (D (a * g * a⁻¹)).trace = (D g).trace := by
  rw [map_mul, map_mul, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Where `D(g)` is unitary, `tr D(g⁻¹) = (tr D(g))*`. -/
theorem trace_map_inv [StarRing R] {g : G} (hD : D g ∈ unitary (Matrix n n R)) :
    (D g⁻¹).trace = star (D g).trace := by
  rw [D.map_inv_eq_star hD, star_eq_conjTranspose, trace_conjTranspose]

end Matrix

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Matter
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Static charges

A static charge in a representation `Q : G →* Matrix k k ℂ` is a matter site whose space is
`ℂ^k`, on which the gauge group acts by `Q`, with vanishing multiplets: no matter operator of the
Hamiltonian moves the charge. Gauss's law at a vertex carrying it requires the flux at the vertex
to combine with `Q` into an invariant. This is the external charge of the strong-coupling
analysis of Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1131–1157 (static charges in a
representation `r` at the ends of a flux tube).

It is used for the charges of `S₃` (`LGTLean/Examples/S3Screening.lean`) and the adjoint charges
of `SU(2)` (`LGTLean/Examples/SU2AdjointScreening.lean`).

## Main definitions

* `LGT.Matter.static` — a static charge in a representation `Q`.

## Main results

* `LGT.Matter.static_charge_apply` — the gauge group acts by the representation matrices.
-/

namespace LGT

/-- **A static charge**: the matter space `ℂ^k` on which the gauge group acts by a representation
`Q`, with vanishing multiplets, so that no matter operator moves the charge. Source:
arXiv:1503.02312v2, lines 1131–1135 (static charges in the representation `r`). -/
def Matter.static {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (Dj : G →* Matrix n n ℂ) {k : Type*} [Fintype k] [DecidableEq k] (Q : G →* Matrix k k ℂ) :
    Matter Dj (Module.End ℂ (k → ℂ)) where
  charge := ((Matrix.toLinAlgEquiv' : Matrix k k ℂ ≃ₐ[ℂ] Module.End ℂ (k → ℂ)).toRingEquiv
    |>.toMonoidHom.comp Q).toHomUnits
  ψ := 0
  ψdag := 0
  charge_ψdag g := by
    ext a
    simp
  charge_ψ g := by
    ext a
    simp

/-- A static charge acts on `ℂ^k` by its representation matrix. -/
theorem Matter.static_charge_apply {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (Dj : G →* Matrix n n ℂ) {k : Type*} [Fintype k] [DecidableEq k] (Q : G →* Matrix k k ℂ)
    (g : G) (w : k → ℂ) :
    ((Matter.static Dj Q).charge g : Module.End ℂ (k → ℂ)) w = Matrix.mulVec (Q g) w :=
  rfl

end LGT

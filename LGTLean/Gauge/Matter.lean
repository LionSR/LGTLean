/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Conj
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Mul

/-!
# The algebra of a matter site

A vertex of a lattice gauge theory carries an algebra `A` of matter operators with a gauge
action of the group `G` by units, and two multiplets `ψdag` and `ψ` of operators transforming
in the representation `D` of the link variable and in its dual.

No commutation or anticommutation relations between the components of the multiplets are
assumed: gauge invariance of the hopping and mass terms does not use them. Spins, hard-core
bosons and fermions are realizations.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 148–153:
`Θ_g ψ†_a Θ_g† = ψ†_b D_{ba}(g)` and `Θ_g ψ_a Θ_g† = D_{ab}(g⁻¹) ψ_b`.

## Main definitions

* `LGT.Matter` — the structure of a matter site on an algebra.
* `LGT.Matter.trivial` — no matter: trivial gauge action and vanishing multiplets.
* `LGT.Matter.invariants` — the operators commuting with the gauge action; a mass term is an
  element of this subalgebra.
-/

open Matrix

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

/-- The structure of a matter site on an algebra `A`, for the gauge group `G` and the
representation `D`: a gauge action by units and multiplets `ψdag`, `ψ` transforming as
`ψdag ↦ ψdag D(g)` (a row vector) and `ψ ↦ D(g⁻¹) ψ` (a column vector).
Source: arXiv:1409.3085v2, lines 148–153. -/
structure Matter (D : G →* Matrix n n 𝕜) (A : Type*) [Ring A] [Algebra 𝕜 A] where
  /-- The gauge transformations `Θ^Q_g` of the matter. -/
  charge : G →* Aˣ
  /-- The annihilation multiplet. -/
  ψ : n → A
  /-- The creation multiplet. -/
  ψdag : n → A
  /-- `Θ_g ψdag_a Θ_g⁻¹ = Σ_b ψdag_b D(g)_{ba}`. -/
  charge_ψdag : ∀ g, conjAlgEquiv 𝕜 (charge g) ∘ ψdag = ψdag ᵥ* liftMatrix A (D g)
  /-- `Θ_g ψ_a Θ_g⁻¹ = Σ_b D(g⁻¹)_{ab} ψ_b`. -/
  charge_ψ : ∀ g, conjAlgEquiv 𝕜 (charge g) ∘ ψ = liftMatrix A (D g⁻¹) *ᵥ ψ

namespace Matter

variable {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A]

/-- No matter at a site: the gauge group acts trivially and the multiplets vanish. A pure gauge
theory has this structure at every vertex. -/
def trivial (D : G →* Matrix n n 𝕜) (A : Type*) [Ring A] [Algebra 𝕜 A] : Matter D A where
  charge := 1
  ψ := 0
  ψdag := 0
  charge_ψdag g := by
    ext a
    simp
  charge_ψ g := by
    ext a
    simp

variable (m : Matter D A)

/-- The matter operators commuting with the gauge action. A mass term of a Kogut–Susskind
Hamiltonian is an element of this subalgebra. -/
def invariants : Subalgebra 𝕜 A :=
  Subalgebra.centralizer 𝕜 (Set.range fun g ↦ (m.charge g : A))

theorem mem_invariants_iff {a : A} :
    a ∈ m.invariants ↔ ∀ g, Commute (m.charge g : A) a := by
  simp only [invariants, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  rfl

end Matter

end LGT

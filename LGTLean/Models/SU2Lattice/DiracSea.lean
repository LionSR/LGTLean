/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DiracSea
import LGTLean.Models.SU2Lattice.Defs

/-!
# The Dirac sea of `SU(2)` lattice gauge theory with staggered fermions

A site of two-colour fermions has the basis `|0⟩`, `ψ†_r |0⟩`, `ψ†_g |0⟩`, `|rg⟩` in which the
fermion number `n = n_r + n_g` is diagonal with values `0, 1, 1, 2`. The empty and the doubly
occupied states are the unique states of numbers `0` and `2`. On an arbitrary lattice with a
staggered mass `m σ_v n_v`, the Dirac sea has the vertices of negative sign doubly occupied and
those of positive sign empty; for `m ≠ 0` the states of energy `-2m #{v | σ v = -1}` are exactly
`|sea⟩ ⊗ φ`, for any state `φ` of the links. This is the instance of
`LGT.GaugeSystem.tensor_staggeredMass_eq_smul_iff` for a two-colour site.

Sources: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 973–977 ("the Dirac sea is the
case with empty even vertices and fully occupied (by two fermions) odd vertices"); Kühn, Zohar,
Cirac and Bañuls, arXiv:1505.04441, lines 74–78.

## Main definitions

* `LGT.SU2Lattice.siteBasis` — the occupation basis of a site.
* `LGT.SU2Lattice.siteOccupation` — the fermion number of a basis state.

## Main results

* `LGT.SU2Lattice.siteNumber_siteBasis` — the fermion number is diagonal in the basis.
* `LGT.SU2Lattice.staggeredMass_eq_smul_iff` — **the ground space is `|sea⟩ ⊗ φ`**.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace SU2Lattice

open DiracSea

/-- The occupation basis of a two-colour site: the empty state `|0⟩` (`inl`), the singly
occupied states `ψ†_a |0⟩` (`inr (inl a)`) and the doubly occupied state (`inr (inr)`). -/
def siteBasis : Module.Basis (Unit ⊕ Fin 2 ⊕ Unit) ℂ SU2Fermion.Site :=
  (Module.Basis.singleton Unit ℂ).prod
    ((Pi.basisFun ℂ (Fin 2)).prod (Module.Basis.singleton Unit ℂ))

/-- The fermion number of a basis state. -/
def siteOccupation : Unit ⊕ Fin 2 ⊕ Unit → ℕ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) fun _ ↦ 2)

/-- The empty basis state. -/
def siteEmpty : Unit ⊕ Fin 2 ⊕ Unit :=
  .inl ()

/-- The doubly occupied basis state. -/
def siteFull : Unit ⊕ Fin 2 ⊕ Unit :=
  .inr (.inr ())

theorem siteBasis_siteEmpty : siteBasis siteEmpty = (1, 0, 0) := by
  ext <;> simp [siteBasis, siteEmpty]

theorem siteBasis_siteFull : siteBasis siteFull = (0, 0, 1) := by
  ext <;> simp [siteBasis, siteFull]

/-- The fermion number is diagonal in the occupation basis. -/
theorem siteNumber_siteBasis (x : Unit ⊕ Fin 2 ⊕ Unit) :
    siteNumber (siteBasis x) = (siteOccupation x : ℂ) • siteBasis x := by
  rcases x with _ | a | _
  · ext <;> simp [siteBasis, siteNumber, siteOccupation]
  · ext i <;> simp [siteBasis, siteNumber, siteOccupation, Pi.single_apply]
  · ext <;> simp [siteBasis, siteNumber, siteOccupation]

theorem isFilling_siteOccupation : IsFilling siteOccupation siteEmpty siteFull where
  num_empty := rfl
  eq_empty x := by rcases x with _ | _ | _ <;> simp [siteOccupation, siteEmpty]
  le_full x := by rcases x with _ | _ | _ <;> simp [siteOccupation, siteFull]
  eq_full x := by rcases x with _ | _ | _ <;> simp [siteOccupation, siteFull]

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] (Λ : Lattice V E) (σ : V → ℤˣ)

/-- **The ground space of the staggered mass term of `SU(2)` lattice gauge theory**: for
`m ≠ 0`, the states of energy `-2m #{v | σ v = -1}` are exactly `|sea⟩ ⊗ φ`, with the vertices of
negative sign doubly occupied and those of positive sign empty. For `m > 0` every other
eigenvalue is `-2m #{v | σ v = -1} + m k` with `k ≥ 1`
(`LGT.GaugeSystem.tensor_staggeredMass_eigenvalue`). Source: arXiv:1503.02312v2, lines 973–977.
-/
theorem staggeredMass_eq_smul_iff {m : ℂ} (hm : m ≠ 0) (ψ : StateSpace V E) :
    (system D hD Λ).staggeredMass σ (fun _ ↦ siteNumber) m ψ =
        (-(m * (seaNumber σ fun _ ↦ 2 : ℂ))) • ψ ↔
      ∃ φ, ψ = (PiTensorProduct.tprod ℂ fun v ↦
        siteBasis (sea σ (fun _ ↦ siteEmpty) (fun _ ↦ siteFull) v)) ⊗ₜ φ :=
  GaugeSystem.tensor_staggeredMass_eq_smul_iff Λ (fun _ ↦ SU2Half.gaugeLink D hD)
    (fun _ ↦ SU2Fermion.matter D) σ (fun _ ↦ siteBasis) (fun _ ↦ siteOccupation)
    (fun _ ↦ siteNumber) (fun _ ↦ siteNumber_siteBasis) (fun _ ↦ siteEmpty) (fun _ ↦ siteFull)
    (fun _ ↦ isFilling_siteOccupation) hm ψ

end SU2Lattice

end LGT

end

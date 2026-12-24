/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Models.FiniteGroupFermion.Lattice

/-!
# A finite gauge group with staggered fermions on the hypercubic torus

The model of `LGTLean.Models.FiniteGroupFermion.Digital` on the periodic hypercubic lattice
`(ℤ_L)^d` (`LGT.hypercubicTorus`) with `L` even: a finite gauge group `G` with links in the
group-element basis, one staggered fermionic mode at every vertex, charged under a character `c`
of `G`, and the Hamiltonian of arXiv:1804.02082, lines 150–188 (`electricZN`, lines 607–613,
for `ℤ_N`),

* `H_E = λ_E Σ_e Π_e`, for an electric operator `Π` commuting with the translations of a link;
* `H_B = Σ_{x, μ < ν} (λ_B Tr U_□(x, μ, ν) + h.c.)`, the plaquettes in both orientations, the
  orientation `(x, ν, μ)` with coupling `λ̄_B`;
* `H_M = M Σ_x (-1)^{Σ_i x_i} ψ†(x) ψ(x)`;
* `H_GM = Σ_{x,μ} (λ_GM ψ†(x) U(x, μ) ψ(x + μ̂) + h.c.)`, the fermions those of the Jordan–Wigner
  construction for an ordering of the vertices.

The model is the instance of `LGT.FiniteGroupFermion.latticeModel` for the parity
`LGT.hypercubicParity`, whose Hermiticity and unitary bonds are those of
`LGTLean.Models.FiniteGroupFermion.Lattice` and `LGTLean.Models.FiniteGroupFermion.LatticeTrotter`.
For `d = 2` the model is that of `LGT.FiniteGroupFermion.model` with the plaquettes indexed by
ordered pairs of directions.

**Scope restriction (finite groups, one-dimensional representation, even hypercubic torus):**
the source treats `U(1)` and `SU(2)` with spinors in the defining representation; here the group
is finite and the representation a character (`d_U = 1`), and the lattice the periodic hypercubic
lattice of even side. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.hypercubicSystem` — the gauge system of the model.
* `LGT.FiniteGroupFermion.hypercubicOrientedPlaquette` — the plaquettes in both orientations.
* `LGT.FiniteGroupFermion.hypercubicModel` — the couplings of the Hamiltonian of the source.

## Main results

* `LGT.FiniteGroupFermion.isPlaquetteReversal_hypercubic` — the plaquettes are listed in both
  orientations, with conjugate couplings.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L d : ℕ}

variable (L d) in
/-- The plaquettes with orientation: a vertex and an ordered pair of different directions. -/
abbrev HypercubicPlaquetteIndex : Type :=
  (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2}

/-- **The plaquettes of the hypercubic torus in both orientations**: `(x, μ, ν)` is the plaquette
`Tr U(x, μ) U(x + μ̂, ν) U†(x + ν̂, μ) U†(x, ν)` of arXiv:1804.02082, `H_B` (line 155), and
`(x, ν, μ)` the same square traversed backwards. -/
def hypercubicOrientedPlaquette (p : HypercubicPlaquetteIndex L d) :
    Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x :=
  ⟨p.1, hypercubicPlaquette p.1 p.2.1.1 p.2.1.2⟩

/-- The reversal of the orientation of a plaquette, exchanging its two directions. -/
def hypercubicPlaquetteSwap (p : HypercubicPlaquetteIndex L d) : HypercubicPlaquetteIndex L d :=
  (p.1, ⟨p.2.1.swap, p.2.2.symm⟩)

/-- The coupling of an oriented plaquette: `λ_B` for `μ < ν` and `λ̄_B` for `μ > ν`, so that the
two orientations give `λ_B Tr U_□ + h.c.` of arXiv:1804.02082, `H_B` (line 155). -/
def hypercubicCoupling (lamB : ℂ) (p : HypercubicPlaquetteIndex L d) : ℂ :=
  if p.2.1.1 < p.2.1.2 then lamB else star lamB

/-- **The two orientations of a plaquette**, exchanged by exchanging its two directions, have
inverse holonomies and conjugate couplings. arXiv:1804.02082, `H_B` (line 155). -/
theorem isPlaquetteReversal_hypercubic (G : Type*) [Group G] (lamB : ℂ) :
    IsPlaquetteReversal G (hypercubicOrientedPlaquette (L := L) (d := d))
      (hypercubicCoupling lamB) hypercubicPlaquetteSwap where
  involutive _ := rfl
  coupling := by
    rintro ⟨x, ⟨⟨μ, ν⟩, h⟩⟩
    rcases lt_or_gt_of_ne h with hlt | hlt <;>
      simp [hypercubicCoupling, hypercubicPlaquetteSwap, hlt, not_lt_of_gt hlt]
  holonomy _ _ := holonomy_hypercubicPlaquette_swap _ _ _ _

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L]
  (hL : 2 ∣ L)

/-- **The gauge system of the model on the hypercubic torus**: links in the group-element basis
and one fermionic mode with staggered charge at every vertex, written as matrices of the
configurations of the links and the matter. -/
abbrev hypercubicSystem :
    GaugeSystem (hypercubicTorus L d) (charRep c) (fun _ ↦ Module.End ℂ (G →₀ ℂ))
      (fun _ ↦ Module.End ℂ (Bool →₀ ℂ))
      (Matrix (((Fin d → ZMod L) × Fin d → G) × MatterConfig (Fin d → ZMod L))
        (((Fin d → ZMod L) × Fin d → G) × MatterConfig (Fin d → ZMod L)) ℂ) :=
  latticeSystem (hypercubicTorus L d) c (hypercubicParity hL)

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)

/-- **The Hamiltonian of the source on the hypercubic torus**: the electric term `λ_E Π` on every
link, the staggered mass `M (-1)^{Σ_i x_i} ψ†ψ` on every vertex, the plaquettes in both
orientations with couplings `λ_B` and `λ̄_B`, and hopping `λ_GM ψ†_x U ψ_{x+μ̂}` along every link
and `λ̄_GM ψ†_{x+μ̂} U† ψ_x` back. arXiv:1804.02082, lines 150–188. -/
abbrev hypercubicModel :
    (hypercubicSystem (d := d) c hL).KogutSusskind (HypercubicPlaquetteIndex L d)
      (((Fin d → ZMod L) × Fin d) × Bool) :=
  latticeModel (hypercubicTorus L d) c (hypercubicParity hL) hypercubicOrientedPlaquette
    (hypercubicCoupling lamB) elec helec lamE lamGM m

end FiniteGroupFermion

end LGT

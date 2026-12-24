/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Models.FiniteGroupFermion.Lattice

/-!
# A finite gauge group with staggered fermions on the open hypercubic lattice

The model of `LGTLean.Models.FiniteGroupFermion.Digital` on the hypercubic lattice
`{0, …, L - 1}^d` with open boundary conditions (`LGT.hypercubicOpen`), the lattice of
arXiv:1804.02082 with `𝒩_links = d (L - 1) L^{d-1}` links (line 587): a finite gauge group `G`
with links in the group-element basis, one staggered fermionic mode at every vertex, charged under
a character `c` of `G`, and the Hamiltonian of arXiv:1804.02082, lines 150–188 (`electricZN`,
lines 607–613, for `ℤ_N`),

* `H_E = λ_E Σ_e Π_e`, for an electric operator `Π` commuting with the translations of a link;
* `H_B = Σ_{x, μ < ν} (λ_B Tr U_□(x, μ, ν) + h.c.)`, the plaquettes of the lattice in both
  orientations, the orientation `(x, ν, μ)` with coupling `λ̄_B`;
* `H_M = M Σ_x (-1)^{Σ_i x_i} ψ†(x) ψ(x)`;
* `H_GM = Σ_{x,μ} (λ_GM ψ†(x) U(x, μ) ψ(x + μ̂) + h.c.)`, the fermions those of the Jordan–Wigner
  construction for an ordering of the vertices.

The staggering `(-1)^{Σ_i x_i}` needs no condition on `L` with open boundary conditions. The
model is the instance of `LGT.FiniteGroupFermion.latticeModel` for the parity
`LGT.hypercubicOpenParity`, whose Hermiticity and unitary bonds are those of
`LGTLean.Models.FiniteGroupFermion.Lattice` and `LGTLean.Models.FiniteGroupFermion.LatticeTrotter`.
The model on the periodic lattice is `LGTLean.Models.FiniteGroupFermion.Hypercubic`.

**Scope restriction (finite groups, one-dimensional representation):** the source treats `U(1)`
and `SU(2)` with spinors in the defining representation; here the group is finite and the
representation a character (`d_U = 1`). Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.hypercubicOpenSystem` — the gauge system of the model.
* `LGT.FiniteGroupFermion.hypercubicOpenOrientedPlaquette` — the plaquettes in both orientations.
* `LGT.FiniteGroupFermion.hypercubicOpenModel` — the couplings of the Hamiltonian of the source.

## Main results

* `LGT.FiniteGroupFermion.isPlaquetteReversal_hypercubicOpen` — the plaquettes are listed in
  both orientations, with conjugate couplings.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L d : ℕ}

/-- **The plaquettes of the open hypercubic lattice in both orientations**: `(x, μ, ν)` is the
plaquette `Tr U(x, μ) U(x + μ̂, ν) U†(x + ν̂, μ) U†(x, ν)` of arXiv:1804.02082, `H_B` (line 155),
and `(x, ν, μ)` the same square traversed backwards. -/
def hypercubicOpenOrientedPlaquette (p : HypercubicOpenPlaquetteIndex L d) :
    Σ x : Fin d → Fin L, (hypercubicOpen L d).Path x x :=
  ⟨p.1.1, hypercubicOpenPlaquette p⟩

/-- The coupling of an oriented plaquette: `λ_B` for `μ < ν` and `λ̄_B` for `μ > ν`, so that the
two orientations give `λ_B Tr U_□ + h.c.` of arXiv:1804.02082, `H_B` (line 155). -/
def hypercubicOpenCoupling (lamB : ℂ) (p : HypercubicOpenPlaquetteIndex L d) : ℂ :=
  if p.1.2.1.1 < p.1.2.1.2 then lamB else star lamB

/-- **The two orientations of a plaquette**, exchanged by exchanging its two directions, have
inverse holonomies and conjugate couplings. arXiv:1804.02082, `H_B` (line 155). -/
theorem isPlaquetteReversal_hypercubicOpen (G : Type*) [Group G] (lamB : ℂ) :
    IsPlaquetteReversal G (hypercubicOpenOrientedPlaquette (L := L) (d := d))
      (hypercubicOpenCoupling lamB) hypercubicOpenPlaquetteSwap where
  involutive := involutive_hypercubicOpenPlaquetteSwap
  coupling := by
    rintro ⟨⟨x, ⟨⟨μ, ν⟩, h⟩⟩, hp⟩
    rcases lt_or_gt_of_ne h with hlt | hlt <;>
      simp [hypercubicOpenCoupling, hypercubicOpenPlaquetteSwap, hlt, not_lt_of_gt hlt]
  holonomy p g := holonomy_hypercubicOpenPlaquette_swap g p

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ)

/-- **The gauge system of the model on the open hypercubic lattice**: links in the group-element
basis and one fermionic mode with staggered charge at every vertex, written as matrices of the
configurations of the links and the matter. -/
abbrev hypercubicOpenSystem :
    GaugeSystem (hypercubicOpen L d) (charRep c) (fun _ ↦ Module.End ℂ (G →₀ ℂ))
      (fun _ ↦ Module.End ℂ (Bool →₀ ℂ))
      (Matrix ((HypercubicOpenLink L d → G) × MatterConfig (Fin d → Fin L))
        ((HypercubicOpenLink L d → G) × MatterConfig (Fin d → Fin L)) ℂ) :=
  latticeSystem (hypercubicOpen L d) c hypercubicOpenParity

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)

/-- **The Hamiltonian of the source on the open hypercubic lattice**: the electric term `λ_E Π`
on every link, the staggered mass `M (-1)^{Σ_i x_i} ψ†ψ` on every vertex, the plaquettes in both
orientations with couplings `λ_B` and `λ̄_B`, and hopping `λ_GM ψ†_x U ψ_{x+μ̂}` along every link
and `λ̄_GM ψ†_{x+μ̂} U† ψ_x` back. arXiv:1804.02082, lines 150–188. -/
abbrev hypercubicOpenModel :
    (hypercubicOpenSystem (L := L) (d := d) c).KogutSusskind (HypercubicOpenPlaquetteIndex L d)
      (HypercubicOpenLink L d × Bool) :=
  latticeModel (hypercubicOpen L d) c hypercubicOpenParity hypercubicOpenOrientedPlaquette
    (hypercubicOpenCoupling lamB) elec helec lamE lamGM m

end FiniteGroupFermion

end LGT

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Models.FiniteGroupFermion.Lattice

/-!
# A finite gauge group with staggered fermions on the hypercubic lattices

The Hamiltonian of arXiv:1804.02082, lines 150–188 (`electricZN`, lines 607–613, for `ℤ_N`), for a
finite gauge group: the model `LGT.FiniteGroupFermion.latticeModel` on

* the periodic hypercubic lattice `(ℤ_L)^d` (`LGT.hypercubicTorus`) with `L` even, and
* the hypercubic lattice `{0, …, L - 1}^d` with open boundary conditions (`LGT.hypercubicOpen`),
  the lattice of the source with `𝒩_links = d (L - 1) L^{d-1}` links (line 587); the staggering
  `(-1)^{Σ_i x_i}` needs no condition on `L` there.

The magnetic term is `H_B = Σ_{x, μ < ν} (λ_B Tr U_□(x, μ, ν) + h.c.)`: the plaquettes are listed
in both orientations, the orientation `(x, ν, μ)` with coupling `λ̄_B`. For `d = 2` the periodic
model is that of `LGT.FiniteGroupFermion.model` with the plaquettes indexed by ordered pairs of
directions.

**Scope restriction (finite groups, one-dimensional representation):** the source treats `U(1)`
and `SU(2)` with spinors in the defining representation; here the group is finite and the
representation a character (`d_U = 1`). Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.hypercubicModel`, `LGT.FiniteGroupFermion.hypercubicOpenModel` — the
  couplings of the Hamiltonian of the source on the periodic and on the open lattice.

## Main results

* `LGT.FiniteGroupFermion.isOrientationReversal_hypercubic`,
  `LGT.FiniteGroupFermion.isOrientationReversal_hypercubicOpen` — the plaquettes are listed in both
  orientations with conjugate couplings.
-/

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux

variable {L d : ℕ}

/-! ### The periodic lattice -/

variable (L d) in
/-- The plaquettes with orientation: a vertex and an ordered pair of different directions. -/
abbrev HypercubicPlaquetteIndex : Type :=
  (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2}

/-- **The plaquettes of the hypercubic torus in both orientations**: `(x, μ, ν)` is the plaquette
`Tr U(x, μ) U(x + μ̂, ν) U†(x + ν̂, μ) U†(x, ν)` of arXiv:1804.02082, `H_B` (line 155), and
`(x, ν, μ)` the same square traversed backwards. -/
def hypercubicOrientedPlaquette (p : HypercubicPlaquetteIndex L d) :
    Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x :=
  ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩

/-- The reversal of the orientation of a plaquette, exchanging its two directions. -/
def hypercubicPlaquetteSwap (p : HypercubicPlaquetteIndex L d) : HypercubicPlaquetteIndex L d :=
  (p.1, ⟨p.2.val.swap, p.2.property.symm⟩)

/-- The reversal of the orientation is an involution. -/
theorem involutive_hypercubicPlaquetteSwap :
    Function.Involutive (hypercubicPlaquetteSwap (L := L) (d := d)) := fun _ ↦ rfl

/-- The coupling of an oriented plaquette: `λ_B` for `μ < ν` and `λ̄_B` for `μ > ν`, so that the
two orientations give `λ_B Tr U_□ + h.c.` of arXiv:1804.02082, `H_B` (line 155). -/
def hypercubicCoupling (lamB : ℂ) (p : HypercubicPlaquetteIndex L d) : ℂ :=
  if p.2.val.1 < p.2.val.2 then lamB else star lamB

/-- The couplings of the two orientations are conjugate. -/
theorem hypercubicCoupling_swap (lamB : ℂ) (p : HypercubicPlaquetteIndex L d) :
    hypercubicCoupling lamB (hypercubicPlaquetteSwap p) = star (hypercubicCoupling lamB p) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, h⟩⟩ := p
  simp only [hypercubicCoupling, hypercubicPlaquetteSwap, Prod.fst_swap, Prod.snd_swap]
  by_cases hlt : μ < ν
  · simp [hlt, not_lt_of_gt hlt]
  · simp [hlt, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)]

/-- The plaquettes of the hypercubic torus are listed in both orientations. -/
theorem isOrientationReversal_hypercubic (G : Type*) [Group G] (lamB : ℂ) :
    IsOrientationReversal G (hypercubicOrientedPlaquette (L := L) (d := d))
      (hypercubicCoupling lamB) hypercubicPlaquetteSwap where
  involutive := involutive_hypercubicPlaquetteSwap
  coupling := hypercubicCoupling_swap lamB
  holonomy _ _ := holonomy_hypercubicPlaquette_swap _ _ _ _

/-- **The Hamiltonian of the source on the hypercubic torus**: the electric term `λ_E Π` on every
link, the staggered mass `M (-1)^{Σ_i x_i} ψ†ψ` on every vertex, the plaquettes in both
orientations with couplings `λ_B` and `λ̄_B`, and hopping `λ_GM ψ†_x U ψ_{x+μ̂}` along every link
and `λ̄_GM ψ†_{x+μ̂} U† ψ_x` back. arXiv:1804.02082, lines 150–188. -/
def hypercubicModel {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L]
    (hL : 2 ∣ L) (elec : Module.End ℂ (G →₀ ℂ))
    (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ) :
    (latticeSystem c (hypercubicTorus L d) (hypercubicParity hL)).KogutSusskind
      (HypercubicPlaquetteIndex L d) (((Fin d → ZMod L) × Fin d) × Bool) :=
  latticeModel c (hypercubicTorus L d) (hypercubicParity hL) elec helec hypercubicOrientedPlaquette
    (hypercubicCoupling lamB) lamE lamGM m

/-! ### The open lattice -/

/-- **The plaquettes of the open hypercubic lattice in both orientations**: `(x, μ, ν)` is the
plaquette `Tr U(x, μ) U(x + μ̂, ν) U†(x + ν̂, μ) U†(x, ν)` of arXiv:1804.02082, `H_B` (line 155),
and `(x, ν, μ)` the same square traversed backwards. -/
def hypercubicOpenOrientedPlaquette (p : HypercubicOpenPlaquetteIndex L d) :
    Σ x : Fin d → Fin L, (hypercubicOpen L d).Path x x :=
  ⟨p.val.1, hypercubicOpenPlaquette p⟩

/-- The coupling of an oriented plaquette: `λ_B` for `μ < ν` and `λ̄_B` for `μ > ν`, so that the
two orientations give `λ_B Tr U_□ + h.c.` of arXiv:1804.02082, `H_B` (line 155). -/
def hypercubicOpenCoupling (lamB : ℂ) (p : HypercubicOpenPlaquetteIndex L d) : ℂ :=
  if p.val.2.val.1 < p.val.2.val.2 then lamB else star lamB

/-- The couplings of the two orientations are conjugate. -/
theorem hypercubicOpenCoupling_swap (lamB : ℂ) (p : HypercubicOpenPlaquetteIndex L d) :
    hypercubicOpenCoupling lamB (hypercubicOpenPlaquetteSwap p) =
      star (hypercubicOpenCoupling lamB p) := by
  obtain ⟨⟨x, ⟨⟨μ, ν⟩, h⟩⟩, hp⟩ := p
  simp only [hypercubicOpenCoupling, hypercubicOpenPlaquetteSwap, Prod.fst_swap, Prod.snd_swap]
  by_cases hlt : μ < ν
  · simp [hlt, not_lt_of_gt hlt]
  · simp [hlt, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)]

/-- The plaquettes of the open hypercubic lattice are listed in both orientations. -/
theorem isOrientationReversal_hypercubicOpen (G : Type*) [Group G] (lamB : ℂ) :
    IsOrientationReversal G (hypercubicOpenOrientedPlaquette (L := L) (d := d))
      (hypercubicOpenCoupling lamB) hypercubicOpenPlaquetteSwap where
  involutive := involutive_hypercubicOpenPlaquetteSwap
  coupling := hypercubicOpenCoupling_swap lamB
  holonomy _ _ := holonomy_hypercubicOpenPlaquette_swap _ _

/-- **The Hamiltonian of the source on the open hypercubic lattice**, with the terms of
`hypercubicModel` on the links and plaquettes of `{0, …, L - 1}^d`. arXiv:1804.02082,
lines 150–188. -/
def hypercubicOpenModel {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ)
    (elec : Module.End ℂ (G →₀ ℂ))
    (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ) :
    (latticeSystem c (hypercubicOpen L d) hypercubicOpenParity).KogutSusskind
      (HypercubicOpenPlaquetteIndex L d) (HypercubicOpenLink L d × Bool) :=
  latticeModel c (hypercubicOpen L d) hypercubicOpenParity elec helec
    hypercubicOpenOrientedPlaquette (hypercubicOpenCoupling lamB) lamE lamGM m

end FiniteGroupFermion

end LGT

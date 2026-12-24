/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.MatterMap
import LGTLean.Models.RepBasisLattice.FockFermion
import LGTLean.Reduction.FermionElimination.HypercubicHamiltonian

/-!
# Lattice gauge theory without fermions in three dimensions

The Kogut–Susskind Hamiltonian with untruncated links in the representation basis and fermions of
`N` colours on the periodic hypercubic lattice `(ℤ_L)^δ`, `L ≥ 2`, in any dimension `δ`, and its
transformed form without fermions, following Zohar and Cirac (arXiv:1805.05347). For `δ = 3` this
is the elimination of the fermions of a lattice gauge theory in `3 + 1` dimensions, which the
source announces without formulas (line 457):

* for a group with an element `z`, `z² = 1`, represented by `-1` on the colours, such as `U(N)`
  and `SU(2N)`: `LGT.RepBasisLattice.globalConj_hypercubicHamiltonian`;
* for every group and representation, in particular `SU(3)` with the fundamental representation,
  with one qubit on every link: `LGT.RepBasisLattice.fockZ2_globalConj_hypercubicHamiltonian`.

The electric energy is any function `f` of the representation on the link, such as the quadratic
Casimir operator, and the couplings are arbitrary functions of the plaquette, the vertex and the
link. They include the staggered mass `M (-1)^{x_1 + ⋯ + x_δ}` and the phases of staggered
fermions in `3 + 1` dimensions (arXiv:1303.5040, line 1616).

## Main definitions

* `LGT.RepBasisLattice.hypercubicCouplings` — the couplings of the Hamiltonian.

## Main results

* `LGT.RepBasisLattice.globalConj_hypercubicHamiltonian`,
  `LGT.RepBasisLattice.fockZ2_globalConj_hypercubicHamiltonian` — the transformed Hamiltonian.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepBasisLattice

open FermionElimination LGT.RepBasis Z2Extension

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {ι : Type*} [DecidableEq ι] {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ} (C : Coupling DJ Dj) {L δ : ℕ}

/-- **The couplings of lattice gauge theory with fermions of `N` colours on the hypercubic torus**:
the electric energy `f J` on every link, the mass `m x Σ_a ψ†_a(x) ψ_a(x)`, the plaquettes in
every pair of directions `μ ≠ ν`, in both orientations, with coupling `β`, and the hopping terms
`t e ψ†(x) U_e ψ(x + μ̂)` and `t' e ψ†(x + μ̂) U_e† ψ(x)`. Source: arXiv:1805.05347, lines 87–117,
for the square lattice. -/
def hypercubicCouplings (f : ι → ℂ)
    (β : (Fin δ → ZMod L) × {μν : Fin δ × Fin δ // μν.1 ≠ μν.2} → ℂ)
    (m : (Fin δ → ZMod L) → ℂ) (t t' : (Fin δ → ZMod L) × Fin δ → ℂ) :
    (fockSystem C (hypercubicTorus L δ)).KogutSusskind
      ((Fin δ → ZMod L) × {μν : Fin δ × Fin δ // μν.1 ≠ μν.2})
      (((Fin δ → ZMod L) × Fin δ) ⊕ ((Fin δ → ZMod L) × Fin δ)) where
  electric _ := electric f
  electric_mem _ := electric_mem_invariants C f
  mass v := m v • ((FermionFock.matter Dj).ψdag ⬝ᵥ (FermionFock.matter Dj).ψ)
  mass_mem _ := Subalgebra.smul_mem _ (FermionFock.matter Dj).dotProduct_ψdag_ψ_mem_invariants _
  plaquette p := ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩
  plaquetteCoupling := β
  hop := Sum.elim
    (fun e ↦ ⟨e.1, e.1 + Pi.single e.2 1, .forward (Λ := hypercubicTorus L δ) e (.nil _)⟩)
    (fun e ↦ ⟨e.1 + Pi.single e.2 1, e.1, .backward (Λ := hypercubicTorus L δ) e (.nil _)⟩)
  hopCoupling := Sum.elim t t'

variable (f : ι → ℂ) (β : (Fin δ → ZMod L) × {μν : Fin δ × Fin δ // μν.1 ≠ μν.2} → ℂ)
  (m : (Fin δ → ZMod L) → ℂ) (t t' : (Fin δ → ZMod L) × Fin δ → ℂ)

theorem isHypercubic_hypercubicCouplings : (hypercubicCouplings C f β m t t').IsHypercubic
    (fun p ↦ p.1) (fun p ↦ p.2.val.1) (fun p ↦ p.2.val.2) where
  ne p := p.2.property
  plaquette _ := rfl
  forward _ := rfl
  backward _ := rfl

theorem commute_parity_hypercubicCouplings_mass (v : Fin δ → ZMod L) :
    Commute FermionFock.parity ((hypercubicCouplings C f β m t t').mass v) :=
  (Commute.sum_right _ _ _ fun a _ ↦ FermionFock.commute_parity_number a).smul_right _

variable [NeZero L] [Fact (1 < L)] [LinearOrder (Fin δ → ZMod L)]

/-- **Lattice gauge theory without fermions in any dimension**, for a group with an element `z`,
`z² = 1`, represented by `-1` on the colours, such as `-1` in `U(N)` and `SU(2N)`: on the vacuum
of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω`, where `H̃` has the same electric and mass terms, the
plaquette terms multiplied by `ξ_p` with coefficient `1`, and the hopping terms of the hard-core
bosons `η = c ψ` with the factors `-i ξ_e` and `i ξ_e`. The operators `P_ℓ` are the signs of `z` in
the representation on the link (`LGT.RepBasisLattice.exists_eliminationSetup_P_eq_electric`).
Source: arXiv:1805.05347, lines 275–302, for the square lattice, and line 457. -/
theorem globalConj_hypercubicHamiltonian {z : G} (hz : z * z = 1) (hDz : Dj z = -1) :
    letI S := fockEliminationSetup C (hypercubicTorus L δ) (hypercubicOrder L δ) hz
    S.globalConj (physEmb _ _ _
        ((hypercubicCouplings C f β m t t').fermionicHamiltonian fun _ ↦ FermionFock.parity)) *
        S.vacuum =
      (∑ e, physEmb _ _ _ ((fockSystem C (hypercubicTorus L δ)).linkEmb e (electric f)) +
        (∑ v, physEmb _ _ _ ((fockSystem C (hypercubicTorus L δ)).matterEmb v
            (m v • ((FermionFock.matter Dj).ψdag ⬝ᵥ (FermionFock.matter Dj).ψ))) +
          (∑ p, β p •
              (((hypercubicPlaquetteXi p.1 (min p.2.val.1 p.2.val.2)
                  (max p.2.val.1 p.2.val.2)).map S.P).prod *
                physEmb _ _ _ ((fockSystem C (hypercubicTorus L δ)).wilsonLoop
                  (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2))) +
            (∑ e, (t e * -Complex.I) •
                (((hypercubicXi e).map S.P).prod *
                  (fockSystem C (hypercubicTorus L δ)).etaHopping (fun _ ↦ FermionFock.parity)
                    (.forward (Λ := hypercubicTorus L δ) e (.nil _))) +
              ∑ e, (t' e * Complex.I) •
                (((hypercubicXi e).map S.P).prod *
                  (fockSystem C (hypercubicTorus L δ)).etaHopping (fun _ ↦ FermionFock.parity)
                    (.backward (Λ := hypercubicTorus L δ) e (.nil _))))))) * S.vacuum :=
  GaugeSystem.globalConj_fermionicHamiltonian_hypercubic
    (isHypercubic_hypercubicCouplings C f β m t t') (fun _ ↦ FermionFock.parity) z
    (fun _ ↦ FermionFock.isJWString_parity Dj) hz hDz
    (commute_parity_hypercubicCouplings_mass C f β m t t')

/-- **Lattice gauge theory without fermions in any dimension, for every gauge group**, in
particular for `SU(3)` with three colours in `3 + 1` dimensions: with a qubit on every link, on
the vacuum of the modes of type II, `𝒰 H' 𝒰† Ω = H̃' Ω`, where `H̃'` has the same electric and mass
terms, and the plaquette and hopping terms are multiplied by the operators `Z` of the links of
their path and by `ξ_p`, `∓ i ξ_e`, products of the operators `X`. Source: arXiv:1805.05347,
lines 364–408, for the square lattice, and line 457. -/
theorem fockZ2_globalConj_hypercubicHamiltonian :
    letI S := fockZ2EliminationSetup C (hypercubicTorus L δ) (hypercubicOrder L δ)
    letI q := qubitSite ((Fin δ → ZMod L) × Fin δ)
    S.globalConj (physEmb _ _ _
        (((hypercubicCouplings C f β m t t').z2Extension
          (fun _ ↦ FermionFock.isJWString_parity Dj) q (qubitSite_commute _)
          (commute_parity_hypercubicCouplings_mass C f β m t t')).fermionicHamiltonian
            fun _ ↦ FermionFock.parity)) * S.vacuum =
      (∑ e, auxLift _ _ _ _ (physEmb _ _ _
          ((fockSystem C (hypercubicTorus L δ)).linkEmb e (electric f))) +
        (∑ v, auxLift _ _ _ _ (physEmb _ _ _
            ((fockSystem C (hypercubicTorus L δ)).matterEmb v
              (m v • ((FermionFock.matter Dj).ψdag ⬝ᵥ (FermionFock.matter Dj).ψ)))) +
          (∑ p, β p •
              (((hypercubicPlaquetteXi p.1 (min p.2.val.1 p.2.val.2)
                  (max p.2.val.1 p.2.val.2)).map S.P).prod *
                (auxLift _ _ _ _ (physEmb _ _ _
                    ((fockSystem C (hypercubicTorus L δ)).wilsonLoop
                      (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2))) *
                  physEmb _ _ _
                    (1 ⊗ₜ GaugeSystem.zString q (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2)))) +
            (∑ e, (t e * -Complex.I) •
                (((hypercubicXi e).map S.P).prod *
                  (auxLift _ _ _ _
                      ((fockSystem C (hypercubicTorus L δ)).etaHopping (fun _ ↦ FermionFock.parity)
                        (.forward (Λ := hypercubicTorus L δ) e (.nil _))) *
                    physEmb _ _ _ (1 ⊗ₜ q e pauliZ))) +
              ∑ e, (t' e * Complex.I) •
                (((hypercubicXi e).map S.P).prod *
                  (auxLift _ _ _ _
                      ((fockSystem C (hypercubicTorus L δ)).etaHopping (fun _ ↦ FermionFock.parity)
                        (.backward (Λ := hypercubicTorus L δ) e (.nil _))) *
                    physEmb _ _ _ (1 ⊗ₜ q e pauliZ))))))) * S.vacuum :=
  GaugeSystem.z2Extension_globalConj_fermionicHamiltonian_hypercubic
    (isHypercubic_hypercubicCouplings C f β m t t')
    (fun _ ↦ FermionFock.isJWString_parity Dj) _ (qubitSite_commute _)
    (commute_parity_hypercubicCouplings_mass C f β m t t')

end RepBasisLattice

end LGT

end

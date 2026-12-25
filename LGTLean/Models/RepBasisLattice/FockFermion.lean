/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RepBasisLattice.FermionElimination
import LGTLean.Reduction.FermionElimination.AuxiliaryU1Equiv
import LGTLean.Realization.FermionFock
import LGTLean.Reduction.FermionElimination.AuxiliaryZ2

/-!
# Fermions of `N` colours with links in the representation basis

The lattice of `LGT.RepBasisLattice` with the fermion site of `N` colours of
`LGT.FermionFock.matter` at every vertex, the Fock space `Λ(ℂⁿ)` with the parity as Jordan–Wigner
string element. This discharges the hypothesis on the matter of
`LGT.RepBasisLattice.globalConj_fermionicHamiltonian` for every group and every representation
`Dj` of it on the colours, and gives the two routes of the fermion elimination of
arXiv:1805.05347:

* with an element `z` of `G` of order two represented by `-1`, such as `-1` in `U(N)` and in
  `SU(2N)` (appendix A, lines 466–514), the elimination `LGT.RepBasisLattice.fockEliminationSetup`;
* for any group, in particular `SU(2N + 1)` (lines 366–368), the elimination
  `LGT.RepBasisLattice.fockZ2EliminationSetup` of the system enlarged by the auxiliary `ℤ₂` gauge
  field on the qubits `⨂_e ℂ²` (Sec. 4, lines 364–450).

## Main definitions

* `LGT.RepBasisLattice.fockSystem` — the gauge system with `N`-colour fermion sites.
* `LGT.RepBasisLattice.fockEliminationSetup` — its fermion elimination with an element `z`.
* `LGT.RepBasisLattice.fockZ2EliminationSetup` — its fermion elimination through the auxiliary
  `ℤ₂` gauge field.
* `LGT.RepBasisLattice.fockPhysicalQuotEquiv` — the physical states of the theory with an
  auxiliary `U(1)` field, modulo the loop fluxes, are the physical states of total charge zero.

## Main results

* `LGT.RepBasisLattice.fockEliminationSetup_vacuum_ne_zero`,
  `LGT.RepBasisLattice.fockZ2EliminationSetup_vacuum_ne_zero` — the vacuum projections of the
  modes of type II are nonzero.
* `LGT.RepBasisLattice.globalConj_fock_unitary` — the transformed Hamiltonian for `U(N)`.
* `LGT.RepBasisLattice.fockZ2_globalConj_fermionicHamiltonian` — the transformed enlarged
  Hamiltonian, for any group.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepBasisLattice

open FermionElimination LGT.RepBasis Z2Extension

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {ι : Type*} [DecidableEq ι] {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ} (C : Coupling DJ Dj)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- **The gauge system with fermion sites of `N` colours**: the link of the coupling `C` on every
link and the Fock space `Λ(ℂⁿ)` of `LGT.FermionFock.matter` at every vertex. Source:
arXiv:1805.05347, lines 66–72. -/
abbrev fockSystem :
    GaugeSystem Λ Dj (fun _ ↦ Module.End ℂ (Space d)) (fun _ ↦ Module.End ℂ (FermionFock.Fock n))
      (Module.End ℂ (StateSpace d (FermionFock.Fock n) V E)) :=
  system C (FermionFock.matter Dj) Λ

variable [Fintype V] [Fintype E]

/-- **The fermion elimination with fermion sites of `N` colours**, for an element `z` of order
two, with the parity of the sites as string element. Source: arXiv:1805.05347, lines 196–220 and
appendix A, lines 466–514. -/
abbrev fockEliminationSetup (O : LinkOrder Λ) {z : G} (hz : z * z = 1) :
    Setup O (AuxAlgebra (Module.End ℂ (StateSpace d (FermionFock.Fock n) V E)) V E) :=
  eliminationSetup C (FermionFock.matter Dj) (FermionFock.isJWString_parity Dj) Λ O hz

/-- The vacuum projection of the modes of type II of `LGT.RepBasisLattice.fockEliminationSetup`
is nonzero. Source: arXiv:1805.05347, lines 205–220 and 257–265. -/
theorem fockEliminationSetup_vacuum_ne_zero [Nontrivial (Space d)] (O : LinkOrder Λ) {z : G}
    (hz : z * z = 1) : (fockEliminationSetup C Λ O hz).vacuum ≠ 0 :=
  eliminationSetup_vacuum_ne_zero C _ _ Λ O hz

/-- **The transformed Hamiltonian for `U(N)` with fermion sites of `N` colours**: the theorem
`LGT.RepBasisLattice.globalConj_fermionicHamiltonian` for the fundamental representation of
`U(N)`, the central element `-1` and the parity of the Fock space as string element. The mass
terms must commute with the parity, as the number operators `LGT.FermionFock.number` do
(`LGT.FermionFock.commute_parity_number`). Source: arXiv:1805.05347, lines 275–302 and
appendix A, lines 471–476. -/
theorem globalConj_fock_unitary [LinearOrder V] {P H : Type*} [Fintype P] [Fintype H]
    {DJ : ∀ J, Matrix.unitaryGroup n ℂ →* Matrix (d J) (d J) ℂ} (C : Coupling DJ (unitaryRep n))
    (O : LinkOrder Λ)
    (K : (fockSystem C Λ).KogutSusskind P H)
    (hmass : ∀ v, Commute FermionFock.parity (K.mass v)) :
    (fockEliminationSetup C Λ O neg_one_mul_neg_one_unitaryGroup).globalConj
        (physEmb _ V E (K.fermionicHamiltonian fun _ ↦ FermionFock.parity)) *
        (fockEliminationSetup C Λ O neg_one_mul_neg_one_unitaryGroup).vacuum =
      (∑ e, physEmb _ V E ((fockSystem C Λ).linkEmb e (K.electric e)) +
        (∑ v, physEmb _ V E ((fockSystem C Λ).matterEmb v (K.mass v)) +
          (∑ p, (K.plaquetteCoupling p * O.pathCoeff (K.plaquette p).2) •
              ((fockEliminationSetup C Λ O neg_one_mul_neg_one_unitaryGroup).pathXi
                  (K.plaquette p).2 *
                physEmb _ V E ((fockSystem C Λ).wilsonLoop (K.plaquette p).2)) +
            ∑ h, (K.hopCoupling h * O.pathCoeff (K.hop h).2.2) •
              ((fockEliminationSetup C Λ O neg_one_mul_neg_one_unitaryGroup).pathXi
                  (K.hop h).2.2 *
                (fockSystem C Λ).etaHopping (fun _ ↦ FermionFock.parity) (K.hop h).2.2)))) *
        (fockEliminationSetup C Λ O neg_one_mul_neg_one_unitaryGroup).vacuum :=
  globalConj_fermionicHamiltonian C _ (FermionFock.isJWString_parity _) Λ O unitaryRep_neg_one
    neg_one_mul_neg_one_unitaryGroup K hmass

/-! ### Any group, through the auxiliary `ℤ₂` gauge field -/

/-- **The fermion elimination through the auxiliary `ℤ₂` gauge field with fermion sites of `N`
colours**, for any group `G` and representation `Dj`, in particular `SU(2N + 1)`: the elimination
`LGT.GaugeSystem.z2EliminationSetup` of `LGT.RepBasisLattice.fockSystem` enlarged by the qubits
`⨂_e ℂ²` of `LGT.Z2Extension.qubitSite`. Source: arXiv:1805.05347, lines 364–408. -/
abbrev fockZ2EliminationSetup (O : LinkOrder Λ) :
    Setup O (AuxAlgebra (Module.End ℂ (StateSpace d (FermionFock.Fock n) V E) ⊗[ℂ]
      Module.End ℂ (QubitSpace E)) V E) :=
  (fockSystem C Λ).z2EliminationSetup (fun _ ↦ FermionFock.isJWString_parity Dj) (qubitSite E)
    (qubitSite_commute E) O

/-- The vacuum projection of the modes of type II of `LGT.RepBasisLattice.fockZ2EliminationSetup`
is nonzero. Source: arXiv:1805.05347, lines 205–220 and 257–265. -/
theorem fockZ2EliminationSetup_vacuum_ne_zero [Nontrivial (Space d)] (O : LinkOrder Λ) :
    (fockZ2EliminationSetup C Λ O).vacuum ≠ 0 := by
  have := SU2Lattice.nontrivial_tensor_of_free (V := V) (E := E) (MM := FermionFock.Fock n)
    (ML := Space d)
  exact (fockSystem C Λ).z2EliminationSetup_vacuum_ne_zero
    (fun _ ↦ FermionFock.isJWString_parity Dj) (qubitSite E) (qubitSite_commute E) O

/-- **The transformed enlarged Hamiltonian with fermion sites of `N` colours**, for any group `G`
and representation `Dj`, in particular the fundamental representation of `SU(2N + 1)`: the
theorem `LGT.GaugeSystem.z2Extension_globalConj_fermionicHamiltonian` with the parity of the Fock
space as string element and the qubits `⨂_e ℂ²`. Source: arXiv:1805.05347, lines 364–408. -/
theorem fockZ2_globalConj_fermionicHamiltonian [LinearOrder V] {P H : Type*} [Fintype P]
    [Fintype H] (O : LinkOrder Λ) (K : (fockSystem C Λ).KogutSusskind P H)
    (hmass : ∀ v, Commute FermionFock.parity (K.mass v)) :
    (fockZ2EliminationSetup C Λ O).globalConj
        (physEmb _ V E ((K.z2Extension (fun _ ↦ FermionFock.isJWString_parity Dj) (qubitSite E)
          (qubitSite_commute E) hmass).fermionicHamiltonian fun _ ↦ FermionFock.parity)) *
        (fockZ2EliminationSetup C Λ O).vacuum =
      (∑ e, auxLift _ _ V E (physEmb _ V E ((fockSystem C Λ).linkEmb e (K.electric e))) +
        (∑ v, auxLift _ _ V E (physEmb _ V E ((fockSystem C Λ).matterEmb v (K.mass v))) +
          (∑ p, (K.plaquetteCoupling p * O.pathCoeff (K.plaquette p).2) •
              ((fockZ2EliminationSetup C Λ O).pathXi (K.plaquette p).2 *
                (auxLift _ _ V E (physEmb _ V E ((fockSystem C Λ).wilsonLoop (K.plaquette p).2)) *
                  physEmb _ V E (1 ⊗ₜ GaugeSystem.zString (qubitSite E) (K.plaquette p).2))) +
            ∑ h, (K.hopCoupling h * O.pathCoeff (K.hop h).2.2) •
              ((fockZ2EliminationSetup C Λ O).pathXi (K.hop h).2.2 *
                (auxLift _ _ V E ((fockSystem C Λ).etaHopping (fun _ ↦ FermionFock.parity)
                    (K.hop h).2.2) *
                  physEmb _ V E (1 ⊗ₜ GaugeSystem.zString (qubitSite E) (K.hop h).2.2)))))) *
        (fockZ2EliminationSetup C Λ O).vacuum :=
  (fockSystem C Λ).z2Extension_globalConj_fermionicHamiltonian _ _ _ O K hmass

/-! ### The auxiliary `U(1)` gauge field -/

section AuxiliaryU1

variable {G n ι V E : Type*} [Group G] [Fintype n] [LinearOrder n] [DecidableEq ι]
  {Dj : G →* Matrix n n ℂ} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ} (C : Coupling DJ Dj) [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (Λ : Lattice V E)

/-- **The physical states of the theory with an auxiliary `U(1)` field, modulo the loop fluxes,
are the physical states of total charge zero**, for fermion sites of `N` colours coupled by
`θ^{n}` and links in the representation basis of any group: `LGT.GaugeSystem.physicalQuotEquiv`
without a hypothesis on the states. Source: arXiv:1905.00652, lines 828–833, corrected on
lattices with closed paths. -/
def fockPhysicalQuotEquiv {r : V} (p : ∀ v, Λ.Path v r) :=
  (fockSystem C Λ).physicalQuotEquiv (fun _ ↦ AuxiliaryU1.fockCharge Dj)
    ((fockSystem C Λ).iSup_auxChargeSpace_eq_top_of_fock _ fun _ _ ↦ rfl) p

end AuxiliaryU1

end RepBasisLattice

end LGT

end

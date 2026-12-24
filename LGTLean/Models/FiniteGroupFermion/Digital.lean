/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Lattice

/-!
# The digital simulation of a finite gauge group with staggered fermions on the torus

The model of Zohar, Farace, Reznik and Cirac on the `L × L` torus with `L` even: a finite gauge
group `G` with links in the group-element basis, one staggered fermionic mode at every vertex,
charged under a character `c` of `G`, and the Hamiltonian `H = H_E + H_B + H_M + H_GM` of
lines 389–425,

* `H_E = λ_E Σ_e Π_e`, for an electric operator `Π` commuting with the translations of a link;
* `H_B = Σ_x (λ_B Tr U_□(x) + h.c.)`, the plaquettes in both orientations;
* `H_M = M Σ_x (-1)^{x₁+x₂} ψ†(x) ψ(x)`;
* `H_GM = Σ_{x,k} (λ_GM ψ†(x) U(x,k) ψ(x+k̂) + h.c.)`, the fermions those of the Jordan–Wigner
  construction for an ordering of the vertices.

The observables are the matrices of the configurations of the links and the matter
(`LGT.GroupElement.matrixSystem`), so the hypotheses `LGT.Digital.HasDigitalStep` of the complete
digital step are properties of this model (`LGT.FiniteGroupFermion.hasDigitalStep`): the links in
the group-element basis, the parity as the Jordan–Wigner string, and the plaquettes listed in both
orientations. With the bound
`exp(‖z/n‖ Σ_k ‖H_k‖)` on the exponentials of the partial sums of the parts, the result is
unconditional: `n` digital time steps of time `t/n`, the eight circuits of `EqSeq` with one
control in each even plaquette, act on `|ψ⟩ ⊗ |e, …, e⟩` as `e^{-iHt}` up to an error of order
`1/n` (`LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le`), which tends to zero
(`LGT.Digital.tendsto_digitalStep_pow_mul_attachKet`).

The Hermitian conjugate of a Wilson loop in the group-element basis is the Wilson loop of the
reversed plaquette (`LGT.Digital.conjTranspose_wilsonLoop`), so the magnetic terms of the two
orientations of a plaquette are `λ_B Tr U_□ + (λ_B Tr U_□)†`
(`LGT.FiniteGroupFermion.sum_plaquetteCoupling_smul_wilsonLoop`).

On the configuration matrices `ψ†_x` is the adjoint of `ψ_x` and the parity is self-adjoint, so
the hop back `ψ†_y U† ψ_x` is the adjoint of the hop forward `ψ†_x U ψ_y`
(`LGT.Digital.conjTranspose_fermionHopping_link`). For real `λ_E` and `M` and a Hermitian electric
operator `Π`, hypotheses implicit in the source, each of the eight parts is Hermitian
(`LGT.FiniteGroupFermion.isHermitian_parts`), and so is `H`
(`LGT.FiniteGroupFermion.isHermitian_fermionicHamiltonian`). The steps are then unitary for real
times, and the error of `n` steps of time `t/n` is at most `t²/(2n) Σ_{i<j} ‖[H_i, H_j]‖`, the
bound `EqSuzuki1` of the source with the exponential factor `1`
(`LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le_of_isHermitian`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the staggered
fermions (lines 188–205), the group-element basis (lines 220–231), the Hamiltonian (lines
389–425), the parts and the Trotter formula (lines 430–452), `EqSeq` (lines 703–709) and the
Trotter error `EqSuzuki1` (lines 1478–1484).

**Scope restriction (finite groups, one-dimensional representation, even torus):** the source
treats compact groups and fermionic spinors in an arbitrary irreducible representation `j`; here
the group is finite and the representation is a character, so there is one fermionic mode at
every vertex, as in the `ℤ₃` example of the source (lines 806–1397). The lattice is the
`L × L` torus with `L` even, as in `LGTLean.Reduction.Digital.Sequence`. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.torusSystem` — the gauge system of the model on the torus.
* `LGT.FiniteGroupFermion.orientedPlaquette` — the plaquettes of the torus in both orientations.
* `LGT.FiniteGroupFermion.model` — the couplings of the Hamiltonian of the source.

## Main results

* `LGT.FiniteGroupFermion.sum_plaquetteCoupling_smul_wilsonLoop` — the magnetic term is
  `Σ_x (λ_B Tr U_□(x) + h.c.)`.
* `LGT.FiniteGroupFermion.hasDigitalStep` — the digital simulation applies to the model.
* `LGT.FiniteGroupFermion.isHermitian_parts` — the eight parts are Hermitian.
* `LGT.FiniteGroupFermion.isHermitian_fermionicHamiltonian` — the Hamiltonian is Hermitian.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital DigitalPart

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) {L : ℕ} [NeZero L]
  (hL : 2 ∣ L)

/-- A shorter instance for the configurations of the matter of the torus. -/
instance : Fintype (MatterConfig (ZMod L × ZMod L)) :=
  inferInstance

/-- A shorter instance for the configurations of the matter of the torus. -/
instance : DecidableEq (MatterConfig (ZMod L × ZMod L)) :=
  inferInstance

/-- **The gauge system of the model**: links in the group-element basis and one fermionic mode
with staggered charge at every vertex of the torus, written as matrices of the configurations of
the links and the matter. -/
abbrev torusSystem :
    GaugeSystem (squareTorus L) (charRep c) (fun _ ↦ Module.End ℂ (G →₀ ℂ))
      (fun _ ↦ Module.End ℂ (Bool →₀ ℂ))
      (Matrix (TorusConfig L G (MatterConfig (ZMod L × ZMod L)))
        (TorusConfig L G (MatterConfig (ZMod L × ZMod L))) ℂ) :=
  latticeSystem c (squareTorus L) (plaquetteParity hL)

/-- **The parity is the Jordan–Wigner string.** -/
theorem parity_mem_invariants (v : ZMod L × ZMod L) :
    parity ℂ ∈ ((torusSystem c hL).matter v).invariants :=
  HardCoreBoson.parity_mem_invariants c _

/-- **The plaquettes of the torus in both orientations**: `(x, false)` is the plaquette at `x`
traversed counterclockwise, `(x, true)` the same plaquette traversed backwards. -/
def orientedPlaquette (p : (ZMod L × ZMod L) × Bool) :
    Σ x : ZMod L × ZMod L, (squareTorus L).Path x x :=
  ⟨p.1, cond p.2 (squarePlaquette p.1).reverse (squarePlaquette p.1)⟩

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)

/-- **The Hamiltonian of the source on the torus**: the electric term `λ_E Π` on every link, the
staggered mass `M (-1)^{x₁+x₂} ψ†ψ` on every vertex, the plaquettes in both orientations with
couplings `λ_B` and `λ̄_B`, and hopping `λ_GM ψ†_x U ψ_y` along every link and `λ̄_GM ψ†_y U† ψ_x`
back. Source: arXiv:1607.08121, lines 389–425. -/
def model :
    (torusSystem c hL).KogutSusskind ((ZMod L × ZMod L) × Bool)
      (((ZMod L × ZMod L) × Bool) × Bool) :=
  latticeModel c (squareTorus L) (plaquetteParity hL) elec helec orientedPlaquette
    (fun p ↦ cond p.2 (star lamB) lamB) lamE lamGM m

/-- **The plaquettes of the model are listed in both orientations.** -/
theorem hasReversedPlaquettes :
    HasReversedPlaquettes (model c hL elec helec lamE lamB lamGM m) := fun _ g ↦
  Lattice.Path.holonomy_reverse g _

/-- **The magnetic term is Hermitian**: the terms of the two orientations of a plaquette add up
to `λ_B Tr U_□ + (λ_B Tr U_□)†`, so the magnetic part of the Hamiltonian is
`H_B = Σ_x (λ_B Tr U_□(x) + h.c.)` of the source. Source: arXiv:1607.08121, lines 389–397. -/
theorem sum_plaquetteCoupling_smul_wilsonLoop :
    ∑ p, (model c hL elec helec lamE lamB lamGM m).plaquetteCoupling p •
        (torusSystem c hL).wilsonLoop ((model c hL elec helec lamE lamB lamGM m).plaquette p).2 =
      ∑ v, (lamB • (torusSystem c hL).wilsonLoop (squarePlaquette v) +
        (lamB • (torusSystem c hL).wilsonLoop (squarePlaquette v))ᴴ) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_bool, add_comm, conjTranspose_smul,
    conjTranspose_wilsonLoop (isGroupElementBasis c _ _) (isLinkDiagonal c _ _)
      (charRep_mem_unitaryGroup c)]
  rfl

variable [LinearOrder (ZMod L × ZMod L)]

/-- The eight parts of the Hamiltonian of the model. -/
abbrev parts : DigitalPart → Matrix (TorusConfig L G (MatterConfig (ZMod L × ZMod L)))
    (TorusConfig L G (MatterConfig (ZMod L × ZMod L))) ℂ :=
  (model c hL elec helec lamE lamB lamGM m).partHamiltonian (fun _ ↦ parity ℂ) (torusPart hL)

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **The digital simulation applies to the model of the source**, with no hypothesis left. So
`LGT.Digital.digitalStep_mul_attachKet` (the eight circuits act on `|ψ⟩ ⊗ |e, …, e⟩` as
`W(τ) = W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_{Be} W_{Bo}`),
`LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le` (the error of `n` steps of time `t/n`) and
`LGT.Digital.tendsto_digitalStep_pow_mul_attachKet` (the convergence to `e^{-iHt}`) hold for it.
Source: arXiv:1607.08121, lines 389–452 and 554–709. -/
theorem hasDigitalStep :
    HasDigitalStep (torusSystem c hL) (fun _ ↦ parity ℂ) linkProj
      (model c hL elec helec lamE lamB lamGM m) (fun _ ↦ lamGM) fun _ ↦ star lamGM where
  isGroupElementBasis := isGroupElementBasis c _ _
  isLinkDiagonal := isLinkDiagonal c _ _
  hasReversedPlaquettes := hasReversedPlaquettes c hL elec helec lamE lamB lamGM m
  string_mem := parity_mem_invariants c hL
  eq_linkHopping := rfl

/-! ### Hermiticity and the Trotter error with `M = 1` -/

section Hermitian

variable (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

omit [NeZero L] [LinearOrder (ZMod L × ZMod L)] in
/-- The two orientations of a plaquette, exchanged. -/
theorem involutive_reverseOrientation :
    Function.Involutive fun p : (ZMod L × ZMod L) × Bool ↦ (p.1, !p.2) :=
  fun p ↦ by simp

omit [Fintype G] [DecidableEq G] [NeZero L] [LinearOrder (ZMod L × ZMod L)] in
/-- **The plaquettes of the torus are listed in both orientations**, with conjugate couplings. -/
theorem isOrientationReversal_orientedPlaquette :
    IsOrientationReversal G (orientedPlaquette (L := L)) (fun p ↦ cond p.2 (star lamB) lamB)
      fun p ↦ (p.1, !p.2) where
  involutive := involutive_reverseOrientation
  coupling p := by rcases p with ⟨v, _ | _⟩ <;> simp
  holonomy g p := by
    rcases p with ⟨v, _ | _⟩ <;> simp [orientedPlaquette, Lattice.Path.holonomy_reverse]

include hlamE hm helecH in
/-- **The eight parts of the Hamiltonian are Hermitian**, for real `λ_E` and `M` and a Hermitian
electric operator `Π`: each part contains, with every term, its Hermitian conjugate. Source:
arXiv:1607.08121, lines 389–446. -/
theorem isHermitian_parts (k : DigitalPart) :
    (parts c hL elec helec lamE lamB lamGM m k).IsHermitian :=
  KogutSusskind.isSelfAdjoint_partHamiltonian _ _ _
    (KogutSusskind.linkHoppingSwap_involutive (involutive_reverseOrientation (L := L)))
    (fun i ↦ by rcases i with _ | _ | _ | _ <;> rfl)
    (fermionicTerm_latticeModel_swap c _ _ helec lamGM
      (isOrientationReversal_orientedPlaquette lamB) hlamE hm helecH) k

include hlamE hm helecH in
/-- **The Hamiltonian of the source is Hermitian**, for real `λ_E` and `M` and a Hermitian
electric operator `Π`, with the Jordan–Wigner fermions of any ordering of the vertices. Source:
arXiv:1607.08121, lines 389–425. -/
theorem isHermitian_fermionicHamiltonian :
    ((model c hL elec helec lamE lamB lamGM m).fermionicHamiltonian
      (fun _ ↦ parity ℂ)).IsHermitian :=
  KogutSusskind.isSelfAdjoint_fermionicHamiltonian _ _
    (KogutSusskind.linkHoppingSwap_involutive (involutive_reverseOrientation (L := L)))
    (fermionicTerm_latticeModel_swap c _ _ helec lamGM
      (isOrientationReversal_orientedPlaquette lamB) hlamE hm helecH)

end Hermitian

end FiniteGroupFermion

end LGT

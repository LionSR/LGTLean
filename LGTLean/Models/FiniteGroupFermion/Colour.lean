/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Digital
import LGTLean.Realization.FermionFockBasis

/-!
# The digital simulation with fermions in a representation of any dimension

The model of `LGTLean.Models.FiniteGroupFermion.Digital` with the matter of the source in full
generality: at every vertex of the `L × L` torus (`L` even) a staggered fermionic spinor
`ψ†_m(x)`, `m = 1, …, N`, in a representation `D : G →* Matrix n n ℂ` of the finite gauge group
`G` (the colours `n`, linearly ordered), and the Hamiltonian `H = H_E + H_B + H_M + H_GM` of lines
389–425 with

* `H_M = M Σ_x (-1)^{x₁+x₂} ψ†_m(x) ψ_m(x)`, the number of fermions of all colours;
* `H_GM = Σ_{x,k} (λ_GM ψ†_m(x) U_{mn}(x,k) ψ_n(x+k̂) + h.c.)`, summed over the colours `m, n`,
  the fermions those of the Jordan–Wigner construction for an ordering of the vertices, with the
  parity `(-1)^{Σ_m n_m}` of a vertex as string element.

The fermions of a vertex live in the Fock space `Λ(ℂⁿ)`, written in its occupation basis
(`LGT.FermionFock.basisMatter`); a gauge transformation `g` acts at the vertex `x` by the second
quantization `θ_g = Λ(D(g))` times `det(D(g⁻¹))^{N_x}`, `N_x = 0` on the even and `1` on the odd
vertices, the staggered charge of lines 195–205. The observables are the matrices of the
configurations: a group element on every link and a set of occupied colours at every vertex. The
hypotheses `LGT.Digital.HasDigitalStep` of the complete digital step are properties of this model
(`LGT.FiniteGroupFermion.Colour.hasDigitalStep`), as in the one-dimensional case: the controlled
gauge transformation `𝒰_W = Σ_g |g⟩⟨g| ⊗ θ_g` of each link realizes `𝒰_W ψ†_n 𝒰_W† = ψ†_m U_mn` for
the spinors of all colours (`LGT.GaugeSystem.conj_gaugeMatterUnit_hoppingTerm`), and the parity and
the mass term are gauge invariant (`LGT.FermionFock.parity_mem_basisMatter_invariants`,
`LGT.FermionFock.number_mem_basisMatter_invariants`). So the result is unconditional: `n` digital
time steps of time `t/n` act on `|ψ⟩ ⊗ |e, …, e⟩` as `e^{-iHt}` up to an error of order `1/n`
(`LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le`), which tends to zero
(`LGT.Digital.tendsto_digitalStep_pow_mul_attachKet`).

In the occupation basis `ψ†_m` is the conjugate transpose of `ψ_m` and the parity is a diagonal
sign, so for a unitary representation `D` (as the irreducible representations of the source
are), real `λ_E`, `M` and a Hermitian `Π` the eight parts of `H` are Hermitian
(`LGT.FiniteGroupFermion.Colour.isHermitian_parts`) and the error of `n` steps is at most
`t²/(2n) Σ_{i<j} ‖[H_i, H_j]‖`, the bound `EqSuzuki1` of the source with the exponential factor
`1` (`LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le_of_isHermitian`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the fermionic
spinors and their staggering (lines 180–205), the group-element basis (lines 220–231), the
Hamiltonian (lines 389–425), the parts and the Trotter formula (lines 430–452), the gauge–matter
steps (lines 613–686), `EqSeq` (lines 703–709) and the Trotter error `EqSuzuki1`
(lines 1478–1484).

**Scope restriction (finite groups, even torus):** the source treats compact groups; here the
group is finite, with links in the group-element basis, and the lattice is the `L × L` torus with
`L` even, as in `LGTLean.Reduction.Digital.Sequence`. The representation of the matter is
arbitrary, not necessarily irreducible. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.Colour.torusSystem` — the gauge system of the model on the torus.
* `LGT.FiniteGroupFermion.Colour.model` — the couplings of the Hamiltonian of the source.

## Main results

* `LGT.FiniteGroupFermion.Colour.hasDigitalStep` — the digital simulation applies to the model.
* `LGT.FiniteGroupFermion.Colour.isHermitian_parts`,
  `LGT.FiniteGroupFermion.Colour.isHermitian_fermionicHamiltonian` — Hermiticity.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

namespace Colour

open GaugeSystem Digital DigitalPart FermionFock

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [LinearOrder n] (D : G →* Matrix n n ℂ) {L : ℕ} [NeZero L] (hL : 2 ∣ L)

/-- **The staggered charge of the spinors**: `θ_g = Λ(D(g))` on the even vertices and
`Λ(D(g)) det(D(g⁻¹))` on the odd ones, so that the filled odd vertices of the Dirac sea are
invariant. Source: arXiv:1607.08121, lines 193–205. -/
def staggeredChar (v : ZMod L × ZMod L) : G →* ℂˣ :=
  if plaquetteParity hL v = 0 then 1 else (detChar D)⁻¹

/-- **The configurations of the matter**: a set of occupied colours at every vertex of the
torus. -/
def MatterConfig (L : ℕ) (n : Type*) : Type _ :=
  ZMod L × ZMod L → Finset n

instance : Fintype (MatterConfig L n) :=
  inferInstanceAs (Fintype (ZMod L × ZMod L → Finset n))

instance : DecidableEq (MatterConfig L n) :=
  inferInstanceAs (DecidableEq (ZMod L × ZMod L → Finset n))

instance : Nonempty (MatterConfig L n) :=
  inferInstanceAs (Nonempty (ZMod L × ZMod L → Finset n))

/-- **The gauge system of the model**: links in the group-element basis and a staggered spinor of
`N` colours at every vertex, written as matrices of the configurations of the links and the
matter. Source: arXiv:1607.08121, lines 180–231. -/
abbrev torusSystem :
    GaugeSystem (squareTorus L) D (fun _ ↦ Module.End ℂ (G →₀ ℂ))
      (fun _ ↦ Module.End ℂ (Finset n →₀ ℂ))
      (Matrix (TorusConfig L G (MatterConfig L n)) (TorusConfig L G (MatterConfig L n)) ℂ) :=
  GroupElement.matrixSystem (squareTorus L) fun v ↦ basisMatter D (staggeredChar D hL v)

/-- **The links of the model are in the group-element basis.** -/
theorem isGroupElementBasis (e : (ZMod L × ZMod L) × Bool) :
    ((torusSystem D hL).link e).IsGroupElementBasis (linkProj e) :=
  GroupElement.isGroupElementBasis_gaugeLink _

/-- The projections of the links onto group elements are diagonal configuration matrices. -/
theorem isLinkDiagonal : IsLinkDiagonal (torusSystem D hL) linkProj := fun e g ↦
  (GroupElement.matrixSystem_linkEmb_diagEnd _ _ e _).trans (by simp only [Pi.single_apply]; rfl)

variable (n) in
/-- **The parity of a vertex**, `(-1)^{Σ_m n_m}`, the Jordan–Wigner string element. -/
abbrev parityOp : Module.End ℂ (Finset n →₀ ℂ) :=
  diagEnd fun s ↦ (-1 : ℂ) ^ s.card

variable (n) in
/-- **The number of fermions of a vertex**, `Σ_m ψ†_m ψ_m`. -/
abbrev numberOp : Module.End ℂ (Finset n →₀ ℂ) :=
  diagEnd fun s ↦ (s.card : ℂ)

/-- **The parity is gauge invariant.** -/
theorem parity_mem_invariants (v : ZMod L × ZMod L) :
    parityOp n ∈ ((torusSystem D hL).matter v).invariants :=
  parity_mem_basisMatter_invariants D _

variable (elec : Module.End ℂ (G →₀ ℂ)) (helec : elec ∈ (GroupElement.gaugeLink D).invariants)
  (lamE lamB lamGM m : ℂ)

/-- **The Hamiltonian of the source on the torus**: the electric term `λ_E Π` on every link, the
staggered mass `M (-1)^{x₁+x₂} ψ†_m ψ_m` on every vertex, the plaquettes in both orientations
with couplings `λ_B` and `λ̄_B`, and hopping `λ_GM ψ†_m(x) U_{mn} ψ_n(y)` along every link and
`λ̄_GM ψ†_m(y) (U†)_{mn} ψ_n(x)` back. Source: arXiv:1607.08121, lines 389–425. -/
def model :
    (torusSystem D hL).KogutSusskind ((ZMod L × ZMod L) × Bool)
      (((ZMod L × ZMod L) × Bool) × Bool) :=
  KogutSusskind.linkHopping (torusSystem D hL) (fun _ ↦ lamE • elec)
    (fun _ ↦ Subalgebra.smul_mem _ helec _)
    (fun v ↦ (m * staggeredSign (plaquetteParity hL) v) • numberOp n)
    (fun _ ↦ Subalgebra.smul_mem _ (number_mem_basisMatter_invariants D _) _) orientedPlaquette
    (fun p ↦ cond p.2 (star lamB) lamB) (fun _ ↦ lamGM) (fun _ ↦ star lamGM)

/-- **The plaquettes of the model are listed in both orientations.** -/
theorem hasReversedPlaquettes :
    HasReversedPlaquettes (model D hL elec helec lamE lamB lamGM m) := fun _ g ↦
  Lattice.Path.holonomy_reverse g _

/-- **The magnetic term is Hermitian** for a unitary representation: the terms of the two
orientations of a plaquette add up to `λ_B Tr U_□ + (λ_B Tr U_□)†`, so the magnetic part of the
Hamiltonian is `H_B = Σ_x (λ_B Tr U_□(x) + h.c.)` of the source. Source: arXiv:1607.08121,
lines 389–397. -/
theorem sum_plaquetteCoupling_smul_wilsonLoop (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    ∑ p, (model D hL elec helec lamE lamB lamGM m).plaquetteCoupling p •
        (torusSystem D hL).wilsonLoop ((model D hL elec helec lamE lamB lamGM m).plaquette p).2 =
      ∑ v, (lamB • (torusSystem D hL).wilsonLoop (squarePlaquette v) +
        (lamB • (torusSystem D hL).wilsonLoop (squarePlaquette v))ᴴ) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_bool, add_comm, conjTranspose_smul,
    conjTranspose_wilsonLoop (isGroupElementBasis D hL) (isLinkDiagonal D hL) hD]
  rfl

variable [LinearOrder (ZMod L × ZMod L)]

/-- The eight parts of the Hamiltonian of the model. -/
abbrev parts : DigitalPart → Matrix (TorusConfig L G (MatterConfig L n))
    (TorusConfig L G (MatterConfig L n)) ℂ :=
  (model D hL elec helec lamE lamB lamGM m).partHamiltonian (fun _ ↦ parityOp n) (torusPart hL)

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **The digital simulation applies to the model of the source**, for a representation of any
dimension and with no hypothesis left. So `LGT.Digital.digitalStep_mul_attachKet` (the eight
circuits act on `|ψ⟩ ⊗ |e, …, e⟩` as `W(τ) = W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_{Be} W_{Bo}`),
`LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le` (the error of `n` steps of time `t/n`) and
`LGT.Digital.tendsto_digitalStep_pow_mul_attachKet` (the convergence to `e^{-iHt}`) hold for it.
Source: arXiv:1607.08121, lines 389–452 and 554–709. -/
theorem hasDigitalStep :
    HasDigitalStep (torusSystem D hL) (fun _ ↦ parityOp n) linkProj
      (model D hL elec helec lamE lamB lamGM m) (fun _ ↦ lamGM) fun _ ↦ star lamGM where
  isGroupElementBasis := isGroupElementBasis D hL
  isLinkDiagonal := isLinkDiagonal D hL
  hasReversedPlaquettes := hasReversedPlaquettes D hL elec helec lamE lamB lamGM m
  string_mem := parity_mem_invariants D hL
  eq_linkHopping := rfl

/-! ### Hermiticity and the Trotter error with `M = 1` -/

section Hermitian

variable (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **The parity is self-adjoint** on the configuration matrices. -/
theorem isSelfAdjointString : IsSelfAdjointString (torusSystem D hL) fun _ ↦ parityOp n :=
  fun v ↦ GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by simp

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **`ψ†_m(x)` is the adjoint of `ψ_m(x)`** on the configuration matrices, for every colour. -/
theorem isAdjointMatter : IsAdjointMatter (torusSystem D hL) := fun v a ↦
  GroupElement.conjTranspose_matrixSystem_matterEmb _ _ v
    (basisMatter_ψdag_single_apply D (staggeredChar D hL v) a)

include hD hlamE hm helecH in
/-- **Every term of the Hamiltonian is sent to its adjoint** by the involution exchanging the two
directions of every link and the two orientations of every plaquette: the hop back
`λ̄_GM ψ†_m(y) (U†)_{mn} ψ_n(x)` is the adjoint of the hop forward `λ_GM ψ†_m(x) U_{mn} ψ_n(y)`,
the reversed plaquette term `λ̄_B Tr U_□̄` the adjoint of `λ_B Tr U_□`, and the electric and mass
terms are self-adjoint, for a unitary representation, real `λ_E`, `M` and a Hermitian `Π`.
Source: arXiv:1607.08121, lines 389–425. -/
theorem fermionicTerm_linkHoppingSwap
    (i : ((ZMod L × ZMod L) × Bool) ⊕ (ZMod L × ZMod L) ⊕ ((ZMod L × ZMod L) × Bool) ⊕
      (((ZMod L × ZMod L) × Bool) × Bool)) :
    (model D hL elec helec lamE lamB lamGM m).fermionicTerm (fun _ ↦ parityOp n)
        (KogutSusskind.linkHoppingSwap (fun p ↦ (p.1, !p.2)) i) =
      star ((model D hL elec helec lamE lamB lamGM m).fermionicTerm (fun _ ↦ parityOp n) i) := by
  have hW : ∀ v, (torusSystem D hL).wilsonLoop (orientedPlaquette (v, true)).2 =
      star ((torusSystem D hL).wilsonLoop (orientedPlaquette (v, false)).2) := fun v ↦
    (conjTranspose_wilsonLoop (isGroupElementBasis D hL) (isLinkDiagonal D hL) hD _).symm
  refine KogutSusskind.fermionicTerm_linkHoppingSwap _ _ _ _ _ _ _ _ _ (fun e ↦ ?_)
    (fun v ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_) (fun _ ↦ rfl) (fun e ↦ ?_) i
  · change star ((torusSystem D hL).linkEmb e (lamE • elec)) = _
    rw [map_smul, star_smul, hlamE]
    exact congrArg _ (GroupElement.conjTranspose_matrixSystem_linkEmb _ _ e helecH)
  · change star ((torusSystem D hL).matterEmb v
      ((m * staggeredSign (plaquetteParity hL) v) • numberOp n)) = _
    rw [map_smul, star_smul, star_mul_staggeredSign _ hm]
    exact congrArg _ (GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
      simp)
  · rcases p with ⟨v, _ | _⟩ <;> simp
  · rcases p with ⟨v, _ | _⟩
    · exact hW v
    · exact (star_star _).symm.trans (congrArg star (hW v)).symm
  · exact conjTranspose_fermionHopping_link (isGroupElementBasis D hL) (isLinkDiagonal D hL) hD
      (isSelfAdjointString D hL) (isAdjointMatter D hL) e

include hD hlamE hm helecH in
/-- **The eight parts of the Hamiltonian are Hermitian**, for a unitary representation, real
`λ_E` and `M` and a Hermitian electric operator `Π`: each part contains, with every term, its
Hermitian conjugate. Source: arXiv:1607.08121, lines 389–446. -/
theorem isHermitian_parts (k : DigitalPart) :
    (parts D hL elec helec lamE lamB lamGM m k).IsHermitian :=
  KogutSusskind.isSelfAdjoint_partHamiltonian _ _ _
    (KogutSusskind.linkHoppingSwap_involutive (involutive_reverseOrientation (L := L)))
    (fun i ↦ by rcases i with _ | _ | _ | _ <;> rfl)
    (fermionicTerm_linkHoppingSwap D hL elec helec lamE lamB lamGM m hD hlamE hm helecH) k

include hD hlamE hm helecH in
/-- **The Hamiltonian of the source is Hermitian**, for a unitary representation, real `λ_E` and
`M` and a Hermitian electric operator `Π`, with the Jordan–Wigner fermions of any ordering of the
vertices. Source: arXiv:1607.08121, lines 389–425. -/
theorem isHermitian_fermionicHamiltonian :
    ((model D hL elec helec lamE lamB lamGM m).fermionicHamiltonian
      (fun _ ↦ parityOp n)).IsHermitian :=
  KogutSusskind.isSelfAdjoint_fermionicHamiltonian _ _
    (KogutSusskind.linkHoppingSwap_involutive (involutive_reverseOrientation (L := L)))
    (fermionicTerm_linkHoppingSwap D hL elec helec lamE lamB lamGM m hD hlamE hm helecH)

end Hermitian

end Colour

end FiniteGroupFermion

end LGT

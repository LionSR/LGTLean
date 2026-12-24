/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Lattice
import LGTLean.Reduction.Digital.SquareSplittings

/-!
# The digital simulation of a finite gauge group with staggered fermions

The model of Zohar, Farace, Reznik and Cirac on a lattice with an even–odd splitting of its links
and its plaquettes (`LGT.Digital.LinkSplitting`, `LGT.Digital.EvenOddSplitting`), in particular on
the open `L × L` lattice of the source for every `L` (`LGT.Digital.rectangleLinks`,
`LGT.Digital.rectanglePlaquettes`, `LGT.FiniteGroupFermion.openPlaquette`) and on the `L × L` torus
for even `L` (`LGT.Digital.torusLinks`, `LGT.Digital.torusPlaquettes`,
`LGT.FiniteGroupFermion.torusPlaquette`): a finite gauge group `G` with links in the group-element
basis, one staggered fermionic mode at every vertex, charged under a character `c` of `G`, and the
Hamiltonian `H = H_E + H_B + H_M + H_GM` of lines 381–425,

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
fermions (lines 189–205), the group-element basis (lines 218–232), the Hamiltonian (lines
381–425), the parts and the Trotter formula (lines 430–452), `EqSeq` (lines 703–709) and the
Trotter error `EqSuzuki1` (lines 1478–1484).

**Scope restriction (finite groups, one-dimensional representation):** the source
treats compact groups and fermionic spinors in an arbitrary irreducible representation `j`; here
the group is finite and the representation is a character, so there is one fermionic mode at
every vertex, as in the `ℤ₃` example of the source (lines 861–1451). Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.orientedPlaquette` — the plaquettes of a lattice in both orientations.
* `LGT.FiniteGroupFermion.openPlaquette`, `LGT.FiniteGroupFermion.torusPlaquette` — the plaquettes
  of the open lattice and of the torus.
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

/-! ### The plaquettes in both orientations -/

section Plaquettes

variable {V E P : Type*} {Λ : Lattice V E}

/-- **The plaquettes of a lattice in both orientations**: `(i, false)` is the plaquette `i`,
`(i, true)` the same plaquette traversed backwards. -/
def orientedPlaquette (plaq : P → Σ x : V, Λ.Path x x) (p : P × Bool) : Σ x : V, Λ.Path x x :=
  ⟨(plaq p.1).1, cond p.2 (plaq p.1).2.reverse (plaq p.1).2⟩

/-- The two orientations of a plaquette, exchanged. -/
theorem involutive_reverseOrientation : Function.Involutive fun p : P × Bool ↦ (p.1, !p.2) :=
  fun p ↦ by simp

/-- **The plaquettes are listed in both orientations**, with conjugate couplings. -/
theorem isOrientationReversal_orientedPlaquette (G : Type*) [Group G]
    (plaq : P → Σ x : V, Λ.Path x x) (lamB : ℂ) :
    IsOrientationReversal G (orientedPlaquette plaq) (fun p ↦ cond p.2 (star lamB) lamB)
      fun p ↦ (p.1, !p.2) where
  involutive := involutive_reverseOrientation
  coupling p := by rcases p with ⟨v, _ | _⟩ <;> simp
  holonomy g p := by
    rcases p with ⟨v, _ | _⟩ <;> simp [orientedPlaquette, Lattice.Path.holonomy_reverse]

variable (L : ℕ) in
/-- The plaquettes of the torus as closed paths. -/
def torusPlaquette (v : ZMod L × ZMod L) : Σ x, (squareTorus L).Path x x :=
  ⟨v, squarePlaquette v⟩

/-- The plaquettes of the open lattice as closed paths. -/
def openPlaquette {m n : ℕ} (p : Fin m × Fin n) : Σ x, (squareRectangle m n).Path x x :=
  ⟨_, rectanglePlaquette p⟩

end Plaquettes

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) {V E P : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  (Γ : LinkSplitting Λ) (Ω : EvenOddSplitting P) (plaq : P → Σ x : V, Λ.Path x x)

/-- **The parity is the Jordan–Wigner string.** -/
theorem parity_mem_invariants (v : V) :
    parity ℂ ∈ ((latticeSystem c Λ Γ.parity).matter v).invariants :=
  HardCoreBoson.parity_mem_invariants c _

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)

/-- **The Hamiltonian of the source on a lattice**: the electric term `λ_E Π` on every link, the
staggered mass `M (-1)^{x₁+x₂} ψ†ψ` on every vertex, the plaquettes in both orientations with
couplings `λ_B` and `λ̄_B`, and hopping `λ_GM ψ†_x U ψ_y` along every link and `λ̄_GM ψ†_y U† ψ_x`
back. Source: arXiv:1607.08121, lines 381–425. -/
def model :
    (latticeSystem c Λ Γ.parity).KogutSusskind (P × Bool) (E × Bool) :=
  latticeModel c Λ Γ.parity elec helec (orientedPlaquette plaq)
    (fun p ↦ cond p.2 (star lamB) lamB) lamE lamGM m

/-- **The plaquettes of the model are listed in both orientations.** -/
theorem hasReversedPlaquettes :
    HasReversedPlaquettes (model c Γ plaq elec helec lamE lamB lamGM m) := fun _ g ↦
  Lattice.Path.holonomy_reverse g _

variable [Fintype P]

/-- **The magnetic term is Hermitian**: the terms of the two orientations of a plaquette add up
to `λ_B Tr U_□ + (λ_B Tr U_□)†`, so the magnetic part of the Hamiltonian is
`H_B = Σ_x (λ_B Tr U_□(x) + h.c.)` of the source. Source: arXiv:1607.08121, lines 389–397. -/
theorem sum_plaquetteCoupling_smul_wilsonLoop :
    ∑ p, (model c Γ plaq elec helec lamE lamB lamGM m).plaquetteCoupling p •
        (latticeSystem c Λ Γ.parity).wilsonLoop
          ((model c Γ plaq elec helec lamE lamB lamGM m).plaquette p).2 =
      ∑ v, (lamB • (latticeSystem c Λ Γ.parity).wilsonLoop (plaq v).2 +
        (lamB • (latticeSystem c Λ Γ.parity).wilsonLoop (plaq v).2)ᴴ) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_bool, add_comm, conjTranspose_smul,
    conjTranspose_wilsonLoop (isGroupElementBasis c _ _) (isLinkDiagonal c _ _)
      (charRep_mem_unitaryGroup c)]
  rfl

variable [LinearOrder V]

/-- The eight parts of the Hamiltonian of the model. -/
abbrev parts : DigitalPart → Matrix (SystemConfig E G (MatterConfig V))
    (SystemConfig E G (MatterConfig V)) ℂ :=
  (model c Γ plaq elec helec lamE lamB lamGM m).partHamiltonian (fun _ ↦ parity ℂ)
    (Γ.termPart Ω.parity)

omit [Fintype P] [LinearOrder V] in
/-- **The digital simulation applies to the model of the source**, with no hypothesis left. So
`LGT.Digital.digitalStep_mul_attachKet` (the eight circuits act on `|ψ⟩ ⊗ |e, …, e⟩` as
`W(τ) = W_M W_E W_{ov} W_{oh} W_{ev} W_{eh} W_{Be} W_{Bo}`),
`LGT.Digital.norm_digitalStep_pow_mul_attachKet_sub_le` (the error of `n` steps of time `t/n`) and
`LGT.Digital.tendsto_digitalStep_pow_mul_attachKet` (the convergence to `e^{-iHt}`) hold for it.
Source: arXiv:1607.08121, lines 381–452 and 554–709. -/
theorem hasDigitalStep :
    HasDigitalStep (latticeSystem c Λ Γ.parity) (fun _ ↦ parity ℂ) linkProj
      (model c Γ plaq elec helec lamE lamB lamGM m) (fun _ ↦ lamGM) fun _ ↦ star lamGM where
  isGroupElementBasis := isGroupElementBasis c _ _
  isLinkDiagonal := isLinkDiagonal c _ _
  hasReversedPlaquettes := hasReversedPlaquettes c Γ plaq elec helec lamE lamB lamGM m
  string_mem := parity_mem_invariants c Γ
  eq_linkHopping := rfl

/-! ### Hermiticity and the Trotter error with `M = 1` -/

section Hermitian

variable (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hlamE hm helecH in
/-- **The eight parts of the Hamiltonian are Hermitian**, for real `λ_E` and `M` and a Hermitian
electric operator `Π`: each part contains, with every term, its Hermitian conjugate. Source:
arXiv:1607.08121, lines 381–447. -/
theorem isHermitian_parts (k : DigitalPart) :
    (parts c Γ Ω plaq elec helec lamE lamB lamGM m k).IsHermitian :=
  KogutSusskind.isSelfAdjoint_partHamiltonian _ _ _
    (KogutSusskind.linkHoppingSwap_involutive involutive_reverseOrientation)
    (fun i ↦ by rcases i with _ | _ | _ | _ <;> rfl)
    (fermionicTerm_latticeModel_swap c _ _ helec lamGM
      (isOrientationReversal_orientedPlaquette G plaq lamB) hlamE hm helecH) k

include hlamE hm helecH in
/-- **The Hamiltonian of the source is Hermitian**, for real `λ_E` and `M` and a Hermitian
electric operator `Π`, with the Jordan–Wigner fermions of any ordering of the vertices. Source:
arXiv:1607.08121, lines 381–425. -/
theorem isHermitian_fermionicHamiltonian :
    ((model c Γ plaq elec helec lamE lamB lamGM m).fermionicHamiltonian
      (fun _ ↦ parity ℂ)).IsHermitian :=
  KogutSusskind.isSelfAdjoint_fermionicHamiltonian _ _
    (KogutSusskind.linkHoppingSwap_involutive involutive_reverseOrientation)
    (fermionicTerm_latticeModel_swap c _ _ helec lamGM
      (isOrientationReversal_orientedPlaquette G plaq lamB) hlamE hm helecH)

end Hermitian

end FiniteGroupFermion

end LGT

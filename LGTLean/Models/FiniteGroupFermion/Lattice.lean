/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementMatrixAdjoint
import LGTLean.Reduction.Digital.DressedHop
import LGTLean.Reduction.Digital.Hermitian

/-!
# A finite gauge group with staggered fermions on a bipartite lattice

The Hamiltonian `H = H_E + H_B + H_M + H_GM` of arXiv:1607.08121 (lines 381–425) and
arXiv:1804.02082 (lines 150–188) on any finite lattice `Λ` with a parity `π : V → ZMod 2` of the
vertices and any family of plaquettes: a finite gauge group `G` with links in the group-element
basis, one staggered fermionic mode at every vertex, charged under a character `c` of `G`, and

* `H_E = λ_E Σ_e Π_e`, for an electric operator `Π` commuting with the translations of a link;
* `H_B = Σ_p β_p Tr U_p`, a sum over plaquettes in both orientations with conjugate couplings, so
  that `H_B = Σ_□ (λ_B Tr U_□ + h.c.)`;
* `H_M = M Σ_x (-1)^{π(x)} ψ†(x) ψ(x)`;
* `H_GM = Σ_e (λ_GM ψ†(x) U_e ψ(y) + h.c.)`, the fermions those of the Jordan–Wigner construction
  for an ordering of the vertices.

The square torus of arXiv:1607.08121 (`LGT.FiniteGroupFermion.model`) and the periodic and open
hypercubic lattices of arXiv:1804.02082 (`LGT.FiniteGroupFermion.hypercubicModel`,
`LGT.FiniteGroupFermion.hypercubicOpenModel`) are instances. The observables are the matrices of
the configurations of the links and the matter (`LGT.GroupElement.matrixSystem`). On them `ψ†_x`
is the adjoint of `ψ_x`, the parity is self-adjoint, and the Wilson loop of a reversed plaquette
is the adjoint one, so for real `λ_E` and `M` and a Hermitian `Π` every term of `H` is sent to its
adjoint by the exchange of the two directions of every link and of the two orientations of every
plaquette (`LGT.FiniteGroupFermion.fermionicTerm_latticeModel_swap`); the parts of `H` are then
Hermitian.

**Scope restriction (finite groups, one-dimensional representation):** the sources treat compact
groups and spinors in an arbitrary irreducible representation; here the group is finite and the
representation a character, so there is one fermionic mode at every vertex. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex` and `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.latticeSystem` — the gauge system of the model.
* `LGT.FiniteGroupFermion.latticeModel` — the couplings of the Hamiltonian of the sources.
* `LGT.FiniteGroupFermion.IsOrientationReversal` — the plaquettes are listed in both orientations.

## Main results

* `LGT.FiniteGroupFermion.fermionicTerm_latticeModel_swap` — every term is sent to its adjoint.
* `LGT.FiniteGroupFermion.mass_latticeModel` — the mass terms are `M (-1)^{π(x)} N_x`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

section Character

variable {G : Type*} [Group G] (c : G →* ℂˣ)

/-- A character of a finite group is unitary: its values are roots of unity. -/
theorem charRep_mem_unitaryGroup [Finite G] (g : G) :
    charRep c g ∈ Matrix.unitaryGroup Unit ℂ := by
  have hpow : (c g : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  have hn : ‖(c g : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow Nat.card_pos.ne'
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, charRep_apply, Finset.univ_unique,
    Finset.sum_singleton, Matrix.one_apply, Subsingleton.elim i j, ite_true]
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  norm_num

/-- **The number operator of a site** `Σ_a ψ†_a ψ_a` is the occupation number `ψ† ψ` of the
two-state site. arXiv:1804.02082, line 1128. -/
theorem matter_number (s : ℤ) : (HardCoreBoson.matter (𝕜 := ℂ) c s).number = number ℂ :=
  ext_site fun o ↦ by cases o <;> simp [Matter.number, HardCoreBoson.matter, number_single]

end Character

section Parity

variable {V : Type*} (π : V → ZMod 2)

/-- **The staggered background charge**: `0` on the even vertices and `1` on the odd ones, so
that an occupied odd vertex carries no charge. Source: arXiv:1607.08121, lines 189–205, and
arXiv:1804.02082, lines 56 and 176–181. -/
def staggeredCharge (v : V) : ℤ :=
  if π v = 0 then 0 else 1

/-- The staggering sign `(-1)^{π(x)}`, `(-1)^{Σ_i x_i}` on a hypercubic lattice, of `H_M`.
arXiv:1804.02082, line 179. -/
def staggeredSign (v : V) : ℂ :=
  if π v = 0 then 1 else -1

/-- The staggered mass `M (-1)^{π(x)}` is real for real `M`. -/
theorem star_mul_staggeredSign {m : ℂ} (hm : star m = m) (v : V) :
    star (m * staggeredSign π v) = m * staggeredSign π v := by
  rw [star_mul', hm, staggeredSign]
  split_ifs <;> simp

/-- The staggered mass `M (-1)^{π(x)}` has norm `‖M‖`. -/
theorem norm_mul_staggeredSign_le (m : ℂ) (v : V) : ‖m * staggeredSign π v‖ ≤ ‖m‖ := by
  rw [norm_mul, staggeredSign]
  split_ifs <;> simp

variable (V) in
/-- **The configurations of the matter**: every vertex empty or occupied. A definition rather than
an abbreviation, so that the instances on the configurations of the links, the matter and the
controls stay small. -/
def MatterConfig : Type _ :=
  V → Bool

instance [Fintype V] [DecidableEq V] : Fintype (MatterConfig V) :=
  inferInstanceAs (Fintype (V → Bool))

instance [Fintype V] : DecidableEq (MatterConfig V) :=
  inferInstanceAs (DecidableEq (V → Bool))

instance : Nonempty (MatterConfig V) :=
  inferInstanceAs (Nonempty (V → Bool))

end Parity

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) (Λ : Lattice V E)
  (π : V → ZMod 2)

/-- **The gauge system of the model**: links in the group-element basis and one fermionic mode
with staggered charge at every vertex, written as matrices of the configurations of the links
and the matter. -/
abbrev latticeSystem :
    GaugeSystem Λ (charRep c) (fun _ ↦ Module.End ℂ (G →₀ ℂ)) (fun _ ↦ Module.End ℂ (Bool →₀ ℂ))
      (Matrix ((E → G) × MatterConfig V) ((E → G) × MatterConfig V) ℂ) :=
  GroupElement.matrixSystem Λ fun v ↦ HardCoreBoson.matter c (staggeredCharge π v)

/-- The group-element projections `|g⟩⟨g|` of the links. -/
abbrev linkProj (_ : E) (g : G) : Module.End ℂ (G →₀ ℂ) :=
  diagEnd (Pi.single g (1 : ℂ))

/-- The links of the model are in the group-element basis. -/
theorem isGroupElementBasis (e : E) :
    ((latticeSystem c Λ π).link e).IsGroupElementBasis (linkProj e) :=
  GroupElement.isGroupElementBasis_gaugeLink _

/-- **The links of the model are diagonal in the group-element basis.** -/
theorem isLinkDiagonal : IsLinkDiagonal (latticeSystem c Λ π) linkProj := fun e g ↦
  (GroupElement.matrixSystem_linkEmb_diagEnd _ _ e _).trans (by simp only [Pi.single_apply]; rfl)

/-- **The parity is self-adjoint** on the configuration matrices. -/
theorem isSelfAdjointString : IsSelfAdjointString (latticeSystem c Λ π) fun _ ↦ parity ℂ :=
  fun v ↦ GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
    cases o <;> simp

/-- **`ψ†_x` is the adjoint of `ψ_x`** on the configuration matrices. -/
theorem isAdjointMatter : IsAdjointMatter (latticeSystem c Λ π) := fun v _ ↦
  GroupElement.conjTranspose_matrixSystem_matterEmb _ _ v HardCoreBoson.create_single_apply_eq_star

/-! ### The Hamiltonian -/

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) {P : Type*}
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (lamE lamGM m : ℂ)

/-- **The Hamiltonian of the sources on a lattice**: the electric term `λ_E Π` on every link, the
staggered mass `M (-1)^{π(x)} ψ†ψ` on every vertex, the plaquettes `plaq` with couplings `β`, and
hopping `λ_GM ψ†_x U ψ_y` along every link and `λ̄_GM ψ†_y U† ψ_x` back. arXiv:1607.08121,
lines 381–425; arXiv:1804.02082, lines 150–188. -/
def latticeModel : (latticeSystem c Λ π).KogutSusskind P (E × Bool) :=
  KogutSusskind.linkHopping (latticeSystem c Λ π) (fun _ ↦ lamE • elec)
    (fun _ ↦ Subalgebra.smul_mem _ helec _) (fun v ↦ (m * staggeredSign π v) • number ℂ)
    (fun _ ↦ Subalgebra.smul_mem _ (number_mem_invariants c _) _) plaq β (fun _ ↦ lamGM)
    (fun _ ↦ star lamGM)

/-- **The mass terms of the model** are `M (-1)^{π(x)} N_x`. arXiv:1804.02082, line 1128. -/
theorem mass_latticeModel (v : V) :
    (latticeModel c Λ π elec helec plaq β lamE lamGM m).mass v =
      (m * staggeredSign π v) • ((latticeSystem c Λ π).matter v).number := by
  change (m * staggeredSign π v) • number ℂ =
    (m * staggeredSign π v) • (HardCoreBoson.matter (𝕜 := ℂ) c (staggeredCharge π v)).number
  rw [matter_number]

variable {Λ} in
/-- **The plaquettes are listed in both orientations**: `ρ` exchanges the orientations, with
conjugate couplings and inverse holonomies, so that `Σ_p β_p Tr U_p = Σ_□ (λ_B Tr U_□ + h.c.)`.
arXiv:1607.08121, lines 389–397; arXiv:1804.02082, `H_B` (line 155). -/
structure IsOrientationReversal (G : Type*) [Group G] (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (ρ : P → P) : Prop where
  /-- Reversing the orientation twice changes nothing. -/
  involutive : Function.Involutive ρ
  /-- The two orientations have conjugate couplings. -/
  coupling : ∀ p, β (ρ p) = star (β p)
  /-- The holonomy of the reversed plaquette is the inverse one. -/
  holonomy : ∀ (g : E → G) (p : P), (plaq (ρ p)).2.holonomy g = ((plaq p).2.holonomy g)⁻¹

variable {elec plaq β lamE m} {ρ : P → P} (hρ : IsOrientationReversal G plaq β ρ)

include hρ in
/-- **Reversing the orientation of a plaquette conjugates its Wilson loop.** arXiv:1607.08121,
lines 389–397 and 527–531; arXiv:1804.02082, `H_B` (line 155). -/
theorem IsOrientationReversal.wilsonLoop (p : P) :
    (latticeSystem c Λ π).wilsonLoop (plaq (ρ p)).2 =
      star ((latticeSystem c Λ π).wilsonLoop (plaq p).2) := by
  rw [star_eq_conjTranspose, conjTranspose_wilsonLoop (isGroupElementBasis c Λ π)
    (isLinkDiagonal c Λ π) (charRep_mem_unitaryGroup c),
    wilsonLoop_eq_diagonal (isGroupElementBasis c Λ π) (isLinkDiagonal c Λ π),
    wilsonLoop_eq_diagonal (isGroupElementBasis c Λ π) (isLinkDiagonal c Λ π)]
  simp only [hρ.holonomy, Lattice.Path.holonomy_reverse]

variable [LinearOrder V] (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hρ hlamE hm helecH in
/-- **Every term of the Hamiltonian is sent to its adjoint** by the involution exchanging the two
directions of every link and the two orientations of every plaquette: the hop back
`λ̄_GM ψ†_y U† ψ_x` is the adjoint of the hop forward `λ_GM ψ†_x U ψ_y`, the reversed plaquette
term `λ̄_B Tr U_□̄` the adjoint of `λ_B Tr U_□`, and the electric and mass terms are self-adjoint
for real `λ_E`, `M` and a Hermitian `Π`. Source: arXiv:1607.08121, lines 381–425. -/
theorem fermionicTerm_latticeModel_swap (i : E ⊕ V ⊕ P ⊕ (E × Bool)) :
    (latticeModel c Λ π elec helec plaq β lamE lamGM m).fermionicTerm (fun _ ↦ parity ℂ)
        (KogutSusskind.linkHoppingSwap ρ i) =
      star ((latticeModel c Λ π elec helec plaq β lamE lamGM m).fermionicTerm
        (fun _ ↦ parity ℂ) i) := by
  refine KogutSusskind.fermionicTerm_linkHoppingSwap _ _ _ _ _ _ _ _ _ (fun e ↦ ?_)
    (fun v ↦ ?_) hρ.coupling (hρ.wilsonLoop c Λ π) (fun _ ↦ rfl) (fun e ↦ ?_) i
  · change star ((latticeSystem c Λ π).linkEmb e (lamE • elec)) = _
    rw [map_smul, star_smul, hlamE]
    exact congrArg _ (GroupElement.conjTranspose_matrixSystem_linkEmb _ _ e helecH)
  · change star ((latticeSystem c Λ π).matterEmb v ((m * staggeredSign π v) • number ℂ)) = _
    rw [map_smul, star_smul, star_mul_staggeredSign π hm]
    exact congrArg _ (GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
      cases o <;> simp)
  · exact conjTranspose_fermionHopping_link (isGroupElementBasis c Λ π) (isLinkDiagonal c Λ π)
      (charRep_mem_unitaryGroup c) (isSelfAdjointString c Λ π) (isAdjointMatter c Λ π) e

end FiniteGroupFermion

end LGT

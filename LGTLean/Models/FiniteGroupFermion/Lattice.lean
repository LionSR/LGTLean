/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementMatrixAdjoint
import LGTLean.Reduction.Digital.Hermitian

/-!
# A finite gauge group with staggered fermions on a lattice with a parity

A finite gauge group `G` with links in the group-element basis and one staggered fermionic mode
at every vertex, charged under a character `c` of `G`, on any finite lattice whose vertices carry
a parity `π : V → ℤ/2`. For real couplings the Hamiltonian is that of arXiv:1607.08121, lines
389–425, and arXiv:1804.02082, lines 150–188,

* `H_E = λ_E Σ_e Π_e`, for an electric operator `Π` commuting with the translations of a link;
* `H_B = Σ_p β_p Tr U_p`, the plaquettes listed in both orientations with conjugate couplings
  (`LGT.Digital.IsPlaquetteReversal`);
* `H_M = M Σ_x (-1)^{π(x)} ψ†(x) ψ(x)`;
* `H_GM = Σ_e (λ_GM ψ†(x) U_e ψ(y) + h.c.)`, the fermions those of the Jordan–Wigner construction
  for an ordering of the vertices.

The square torus (`LGT.FiniteGroupFermion.model`), the hypercubic torus and the open hypercubic
lattice are instances, with the parity of the sum of the coordinates.

**Scope restriction (finite groups, one-dimensional representation):** the sources treat `U(1)`
and `SU(2)` with spinors in the defining representation; here the group is finite and the
representation a character (`d_U = 1`). Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex` and `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.staggeredCharge`, `LGT.FiniteGroupFermion.staggeredSign` — the
  staggering of a parity.
* `LGT.FiniteGroupFermion.latticeSystem` — the gauge system of the model.
* `LGT.FiniteGroupFermion.latticeModel` — the couplings of the Hamiltonian.

## Main results

* `LGT.FiniteGroupFermion.isSelfAdjoint_electric`, `LGT.FiniteGroupFermion.isSelfAdjoint_mass` —
  the electric and mass terms are self-adjoint for real `λ_E`, `M` and a Hermitian `Π`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

/-! ### The staggering of a parity -/

section Staggered

variable {V : Type*} (par : V → ZMod 2)

/-- **The staggered background charge**: `0` on the even vertices and `1` on the odd ones, so
that an occupied odd vertex carries no charge. Source: arXiv:1607.08121, lines 188–205;
arXiv:1804.02082, lines 56 and 176–181. -/
def staggeredCharge (v : V) : ℤ :=
  if par v = 0 then 0 else 1

/-- The staggering sign `(-1)^{π(x)}` of the mass term. arXiv:1804.02082, line 179. -/
def staggeredSign (v : V) : ℂ :=
  if par v = 0 then 1 else -1

/-- The staggered mass `M (-1)^{π(x)}` is real for real `M`. -/
theorem star_mul_staggeredSign {m : ℂ} (hm : star m = m) (v : V) :
    star (m * staggeredSign par v) = m * staggeredSign par v := by
  rw [star_mul', hm, staggeredSign]
  split_ifs <;> simp

/-- The staggered mass `M (-1)^{π(x)}` has norm `‖M‖`. -/
theorem norm_mul_staggeredSign_le (m : ℂ) (v : V) : ‖m * staggeredSign par v‖ ≤ ‖m‖ := by
  rw [norm_mul, staggeredSign]
  split_ifs <;> simp

/-- **The configurations of the matter**: every vertex empty or occupied. A definition rather
than an abbreviation, so that the instances on the configurations of the links, the matter and
the controls stay small. -/
def MatterConfig (V : Type*) : Type _ :=
  V → Bool

instance [Fintype V] [DecidableEq V] : Fintype (MatterConfig V) :=
  inferInstanceAs (Fintype (V → Bool))

instance [Fintype V] : DecidableEq (MatterConfig V) :=
  inferInstanceAs (DecidableEq (V → Bool))

instance : Nonempty (MatterConfig V) :=
  inferInstanceAs (Nonempty (V → Bool))

end Staggered

variable {G : Type*} [Group G]

/-- A character of a finite group is unitary: its values are roots of unity. -/
theorem charRep_mem_unitaryGroup [Finite G] (c : G →* ℂˣ) (g : G) :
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

/-! ### The gauge system -/

variable [Fintype G] [DecidableEq G] {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E]

/-- **The gauge system of the model**: links in the group-element basis and one fermionic mode
with staggered charge at every vertex, written as matrices of the configurations of the links
and the matter. -/
abbrev latticeSystem (Λ : Lattice V E) (c : G →* ℂˣ) (par : V → ZMod 2) :
    GaugeSystem Λ (charRep c) (fun _ ↦ Module.End ℂ (G →₀ ℂ)) (fun _ ↦ Module.End ℂ (Bool →₀ ℂ))
      (Matrix ((E → G) × MatterConfig V) ((E → G) × MatterConfig V) ℂ) :=
  GroupElement.matrixSystem Λ fun v ↦ HardCoreBoson.matter c (staggeredCharge par v)

/-- The group-element projections `|g⟩⟨g|` of the links. -/
abbrev linkProj {E : Type*} (_ : E) (g : G) : Module.End ℂ (G →₀ ℂ) :=
  diagEnd (Pi.single g (1 : ℂ))

section System

variable {Λ : Lattice V E} {c : G →* ℂˣ} {par : V → ZMod 2}

/-- The links of the model are in the group-element basis. -/
theorem isGroupElementBasis (e : E) :
    ((latticeSystem Λ c par).link e).IsGroupElementBasis (linkProj e) :=
  GroupElement.isGroupElementBasis_gaugeLink _

/-- **The links of the model are diagonal in the group-element basis.** -/
theorem isLinkDiagonal : IsLinkDiagonal (latticeSystem Λ c par) linkProj := fun e g ↦
  (GroupElement.matrixSystem_linkEmb_diagEnd _ _ e _).trans (by simp only [Pi.single_apply]; rfl)

/-- **The parity is gauge invariant**: it is the Jordan–Wigner string. -/
theorem parity_mem_invariants (v : V) :
    parity ℂ ∈ ((latticeSystem Λ c par).matter v).invariants :=
  HardCoreBoson.parity_mem_invariants c _

/-- **The parity is self-adjoint** on the configuration matrices. -/
theorem isSelfAdjointString : IsSelfAdjointString (latticeSystem Λ c par) fun _ ↦ parity ℂ :=
  fun v ↦ GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
    cases o <;> simp

/-- **`ψ†_x` is the adjoint of `ψ_x`** on the configuration matrices. -/
theorem isAdjointMatter : IsAdjointMatter (latticeSystem Λ c par) := fun v _ ↦
  GroupElement.conjTranspose_matrixSystem_matterEmb _ _ v HardCoreBoson.create_single_apply_eq_star

/-- **The electric term of a link is self-adjoint**, for real `λ_E` and a Hermitian `Π`. -/
theorem isSelfAdjoint_electric {elec : Module.End ℂ (G →₀ ℂ)} {lamE : ℂ} (hlamE : star lamE = lamE)
    (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
    (e : E) : IsSelfAdjoint ((latticeSystem Λ c par).linkEmb e (lamE • elec)) := by
  rw [IsSelfAdjoint, map_smul, star_smul, hlamE]
  exact congrArg _ (GroupElement.conjTranspose_matrixSystem_linkEmb _ _ e helecH)

/-- **The mass term of a vertex is self-adjoint**, for a real coefficient. -/
theorem isSelfAdjoint_mass {μ : ℂ} (hμ : star μ = μ) (v : V) :
    IsSelfAdjoint ((latticeSystem Λ c par).matterEmb v (μ • number ℂ)) := by
  rw [IsSelfAdjoint, map_smul, star_smul, hμ]
  exact congrArg _ (GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
    cases o <;> simp)

end System

/-! ### The Hamiltonian -/

variable (Λ : Lattice V E) (c : G →* ℂˣ) (par : V → ZMod 2) {P : Type*}
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamGM m : ℂ)

/-- **The Hamiltonian of the source on a lattice with a parity**: the electric term `λ_E Π` on
every link, the staggered mass `M (-1)^{π(x)} ψ†ψ` on every vertex, the plaquettes `plaq` with
couplings `β`, and hopping `λ_GM ψ†_x U ψ_y` along every link and `λ̄_GM ψ†_y U† ψ_x` back.
Source: arXiv:1607.08121, lines 389–425; arXiv:1804.02082, lines 150–188. -/
def latticeModel : (latticeSystem Λ c par).KogutSusskind P (E × Bool) :=
  KogutSusskind.linkHopping (latticeSystem Λ c par) (fun _ ↦ lamE • elec)
    (fun _ ↦ Subalgebra.smul_mem _ helec _) (fun v ↦ (m * staggeredSign par v) • number ℂ)
    (fun _ ↦ Subalgebra.smul_mem _ (number_mem_invariants c _) _) plaq β (fun _ ↦ lamGM)
    (fun _ ↦ star lamGM)

variable {Λ par plaq β lamE m} (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => latticeModel Λ c par plaq β elec helec lamE lamGM m

include hlamE helecH in
/-- **The electric term of the model is Hermitian**, for real `λ_E` and a Hermitian `Π`. -/
theorem isHermitian_electric :
    ((latticeSystem Λ c par).electric (𝕂).electric).IsHermitian :=
  isSelfAdjoint_sum _ fun e _ ↦ isSelfAdjoint_electric hlamE helecH e

include hm in
/-- **The mass term of the model is Hermitian**, for real `M`. -/
theorem isHermitian_mass :
    (∑ v, (latticeSystem Λ c par).matterEmb v ((𝕂).mass v)).IsHermitian :=
  isSelfAdjoint_sum _ fun v _ ↦ isSelfAdjoint_mass (star_mul_staggeredSign par hm v) v

/-- **The magnetic term of the model is Hermitian** when the plaquettes are listed in both
orientations. -/
theorem isHermitian_magnetic [Fintype P] {ρ : P → P} (hρ : IsPlaquetteReversal G plaq β ρ) :
    (∑ p, (𝕂).plaquetteCoupling p •
      (latticeSystem Λ c par).wilsonLoop ((𝕂).plaquette p).2).IsHermitian :=
  hρ.isHermitian_magnetic isGroupElementBasis isLinkDiagonal (charRep_mem_unitaryGroup c)

include hlamE hm helecH in
/-- **Every term of the Hamiltonian is sent to its adjoint** by the involution exchanging the two
directions of every link and the two orientations of every plaquette: the hop back
`λ̄_GM ψ†_y U† ψ_x` is the adjoint of the hop forward `λ_GM ψ†_x U ψ_y`, the reversed plaquette
term `λ̄_B Tr U_□̄` the adjoint of `λ_B Tr U_□`, and the electric and mass terms are self-adjoint
for real `λ_E`, `M` and a Hermitian `Π`. Source: arXiv:1607.08121, lines 389–425. -/
theorem fermionicTerm_linkHoppingSwap [LinearOrder V] {ρ : P → P}
    (hρ : IsPlaquetteReversal G plaq β ρ) (i : E ⊕ V ⊕ P ⊕ (E × Bool)) :
    (𝕂).fermionicTerm (fun _ ↦ parity ℂ) (KogutSusskind.linkHoppingSwap ρ i) =
      star ((𝕂).fermionicTerm (fun _ ↦ parity ℂ) i) :=
  hρ.fermionicTerm_linkHoppingSwap isGroupElementBasis isLinkDiagonal (charRep_mem_unitaryGroup c)
    isSelfAdjointString isAdjointMatter _ _ _ (isSelfAdjoint_electric hlamE helecH)
    (fun v ↦ isSelfAdjoint_mass (star_mul_staggeredSign par hm v) v) i

end FiniteGroupFermion

end LGT

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Models.FiniteGroupFermion.Digital
import LGTLean.Reduction.Digital.TrotterSharpNested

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

The three parts `H_B`, `H_E`, `H_M` are Hermitian for real `λ_E`, `M` and a Hermitian `Π`, and
every gauge–matter term is a unitary bond with coefficients the functions of the link
configuration (`LGT.Digital.linkBond`). For `d = 2` the model is that of
`LGT.FiniteGroupFermion.model` with the plaquettes indexed by ordered pairs of directions.

The lattice of the source has open boundary conditions; the model on it, for a unitary
representation of any dimension, is `LGTLean.Models.FiniteGroupFermion.HypercubicOpen`.

## Main definitions

* `LGT.FiniteGroupFermion.hypercubicSystem` — the gauge system of the model.
* `LGT.FiniteGroupFermion.hypercubicOrientedPlaquette` — the plaquettes in both orientations.
* `LGT.FiniteGroupFermion.hypercubicModel` — the couplings of the Hamiltonian of the source.
* `LGT.FiniteGroupFermion.hypercubicBond` — the unitary bonds of the links.

## Main results

* `LGT.FiniteGroupFermion.isHermitian_magnetic_hypercubic`,
  `LGT.FiniteGroupFermion.isHermitian_electric_hypercubic`,
  `LGT.FiniteGroupFermion.isHermitian_mass_hypercubic` — the parts are Hermitian.
* `LGT.FiniteGroupFermion.bondTerm_hypercubicModel` — the bonds are unitary bonds.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L d : ℕ}

/-- **The staggered background charge** on the hypercubic torus: `0` on the even vertices and
`1` on the odd ones. arXiv:1804.02082, lines 56 and 176–181. -/
def hypercubicStaggeredCharge (hL : 2 ∣ L) (v : Fin d → ZMod L) : ℤ :=
  if hypercubicParity hL v = 0 then 0 else 1

/-- The staggering sign `(-1)^{Σ_i x_i}` of `H_M`, arXiv:1804.02082, line 179. -/
def hypercubicStaggeredSign (hL : 2 ∣ L) (v : Fin d → ZMod L) : ℂ :=
  if hypercubicParity hL v = 0 then 1 else -1

variable (L d) in
/-- **The configurations of the matter** on the hypercubic torus: every vertex empty or
occupied. A definition rather than an abbreviation, as `LGT.FiniteGroupFermion.MatterConfig`. -/
def HypercubicMatterConfig : Type :=
  (Fin d → ZMod L) → Bool

instance [NeZero L] : Fintype (HypercubicMatterConfig L d) :=
  inferInstanceAs (Fintype ((Fin d → ZMod L) → Bool))

instance [NeZero L] : DecidableEq (HypercubicMatterConfig L d) :=
  inferInstanceAs (DecidableEq ((Fin d → ZMod L) → Bool))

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

/-- The reversal of the orientation is an involution. -/
theorem involutive_hypercubicPlaquetteSwap :
    Function.Involutive (hypercubicPlaquetteSwap (L := L) (d := d)) := fun _ ↦ rfl

/-- The coupling of an oriented plaquette: `λ_B` for `μ < ν` and `λ̄_B` for `μ > ν`, so that the
two orientations give `λ_B Tr U_□ + h.c.` of arXiv:1804.02082, `H_B` (line 155). -/
def hypercubicCoupling (lamB : ℂ) (p : HypercubicPlaquetteIndex L d) : ℂ :=
  if p.2.1.1 < p.2.1.2 then lamB else star lamB

/-- The couplings of the two orientations are conjugate. -/
theorem hypercubicCoupling_swap (lamB : ℂ) (p : HypercubicPlaquetteIndex L d) :
    hypercubicCoupling lamB (hypercubicPlaquetteSwap p) = star (hypercubicCoupling lamB p) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, h⟩⟩ := p
  simp only [hypercubicCoupling, hypercubicPlaquetteSwap, Prod.fst_swap, Prod.snd_swap]
  by_cases hlt : μ < ν
  · simp [hlt, not_lt_of_gt hlt]
  · simp [hlt, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L]
  (hL : 2 ∣ L)

/-- **The gauge system of the model on the hypercubic torus**: links in the group-element basis
and one fermionic mode with staggered charge at every vertex, written as matrices of the
configurations of the links and the matter. -/
abbrev hypercubicSystem :
    GaugeSystem (hypercubicTorus L d) (charRep c) (fun _ ↦ Module.End ℂ (G →₀ ℂ))
      (fun _ ↦ Module.End ℂ (Bool →₀ ℂ))
      (Matrix (((Fin d → ZMod L) × Fin d → G) × HypercubicMatterConfig L d)
        (((Fin d → ZMod L) × Fin d → G) × HypercubicMatterConfig L d) ℂ) :=
  GroupElement.matrixSystem (hypercubicTorus L d) fun v ↦
    HardCoreBoson.matter c (hypercubicStaggeredCharge hL v)

/-- The group-element projections `|g⟩⟨g|` of the links. -/
abbrev hypercubicLinkProj (_ : (Fin d → ZMod L) × Fin d) (g : G) : Module.End ℂ (G →₀ ℂ) :=
  diagEnd (Pi.single g (1 : ℂ))

/-- The links of the model are in the group-element basis. -/
theorem isGroupElementBasis_hypercubic (e : (Fin d → ZMod L) × Fin d) :
    ((hypercubicSystem c hL).link e).IsGroupElementBasis (hypercubicLinkProj e) :=
  GroupElement.isGroupElementBasis_gaugeLink _

/-- **The links of the model are diagonal in the group-element basis.** -/
theorem isLinkDiagonal_hypercubic :
    IsLinkDiagonal (hypercubicSystem (d := d) c hL) hypercubicLinkProj := fun e g ↦
  (GroupElement.matrixSystem_linkEmb_diagEnd _ _ e _).trans (by simp only [Pi.single_apply]; rfl)

/-- **Reversing the orientation of a plaquette conjugates its Wilson loop**: in the
group-element basis `W_{(x,ν,μ)} = W_{(x,μ,ν)}†`, since the holonomy of `(x, ν, μ)` is the
inverse of that of `(x, μ, ν)`. arXiv:1804.02082, `H_B` (line 155). -/
theorem wilsonLoop_hypercubicPlaquetteSwap (p : HypercubicPlaquetteIndex L d) :
    (hypercubicSystem (d := d) c hL).wilsonLoop
        (hypercubicOrientedPlaquette (hypercubicPlaquetteSwap p)).2 =
      star ((hypercubicSystem (d := d) c hL).wilsonLoop (hypercubicOrientedPlaquette p).2) := by
  rw [star_eq_conjTranspose, conjTranspose_wilsonLoop (isGroupElementBasis_hypercubic c hL)
      (isLinkDiagonal_hypercubic c hL) (charRep_mem_unitaryGroup c),
    wilsonLoop_eq_diagonal (isGroupElementBasis_hypercubic c hL) (isLinkDiagonal_hypercubic c hL),
    wilsonLoop_eq_diagonal (isGroupElementBasis_hypercubic c hL) (isLinkDiagonal_hypercubic c hL)]
  congr 1
  funext q
  rw [Lattice.Path.holonomy_reverse]
  exact congrArg (fun g ↦ (charRep c g).trace) (holonomy_hypercubicPlaquette_swap _ _ _ _)

omit [Fintype G] [DecidableEq G] [NeZero L] in
/-- **The number operator of a site** `Σ_a ψ†_a ψ_a` is the occupation number `ψ† ψ` of the
two-state site. arXiv:1804.02082, line 1131. -/
theorem matter_number (s : ℤ) : (HardCoreBoson.matter (𝕜 := ℂ) c s).number = number ℂ :=
  ext_site fun o ↦ by cases o <;> simp [Matter.number, HardCoreBoson.matter, number_single]

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)

/-- **The Hamiltonian of the source on the hypercubic torus**: the electric term `λ_E Π` on every
link, the staggered mass `M (-1)^{Σ_i x_i} ψ†ψ` on every vertex, the plaquettes in both
orientations with couplings `λ_B` and `λ̄_B`, and hopping `λ_GM ψ†_x U ψ_{x+μ̂}` along every link
and `λ̄_GM ψ†_{x+μ̂} U† ψ_x` back. arXiv:1804.02082, lines 150–188. -/
def hypercubicModel :
    (hypercubicSystem (d := d) c hL).KogutSusskind (HypercubicPlaquetteIndex L d)
      (((Fin d → ZMod L) × Fin d) × Bool) :=
  KogutSusskind.linkHopping (hypercubicSystem (d := d) c hL) (fun _ ↦ lamE • elec)
    (fun _ ↦ Subalgebra.smul_mem _ helec _) (fun v ↦ (m * hypercubicStaggeredSign hL v) • number ℂ)
    (fun _ ↦ Subalgebra.smul_mem _ (number_mem_invariants c _) _) hypercubicOrientedPlaquette
    (hypercubicCoupling lamB) (fun _ ↦ lamGM) (fun _ ↦ star lamGM)

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => hypercubicModel (d := d) c hL elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => hypercubicSystem (d := d) c hL

/-- **The magnetic term of the model is Hermitian**: the two orientations of a plaquette carry
conjugate couplings and conjugate Wilson loops, `H_B = Σ_{x, μ < ν} (λ_B Tr U_□ + h.c.)`.
arXiv:1804.02082, `H_B` (line 155). -/
theorem isHermitian_magnetic_hypercubic :
    (∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, star_sum]
  refine Fintype.sum_bijective hypercubicPlaquetteSwap
    involutive_hypercubicPlaquetteSwap.bijective _ _ fun p ↦ ?_
  change star (hypercubicCoupling lamB p • (𝕊).wilsonLoop (hypercubicOrientedPlaquette p).2) =
    hypercubicCoupling lamB (hypercubicPlaquetteSwap p) •
      (𝕊).wilsonLoop (hypercubicOrientedPlaquette (hypercubicPlaquetteSwap p)).2
  rw [star_smul, hypercubicCoupling_swap, wilsonLoop_hypercubicPlaquetteSwap]

/-- **The parity is self-adjoint** on the configuration matrices. -/
theorem isSelfAdjointString_hypercubic :
    IsSelfAdjointString (hypercubicSystem (d := d) c hL) fun _ ↦ parity ℂ :=
  fun v ↦ GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
    cases o <;> simp

/-- **`ψ†_x` is the adjoint of `ψ_x`** on the configuration matrices. -/
theorem isAdjointMatter_hypercubic : IsAdjointMatter (hypercubicSystem (d := d) c hL) :=
  fun v _ ↦ GroupElement.conjTranspose_matrixSystem_matterEmb _ _ v
    HardCoreBoson.create_single_apply_eq_star

variable [LinearOrder (Fin d → ZMod L)] (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hlamE hm helecH in
/-- **Every term of the Hamiltonian is sent to its adjoint** by the involution exchanging the two
directions of every link and the two orientations of every plaquette, for real `λ_E`, `M` and a
Hermitian `Π`. arXiv:1804.02082, lines 150–188. -/
theorem fermionicTerm_hypercubicSwap
    (i : ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) ⊕ HypercubicPlaquetteIndex L d ⊕
      (((Fin d → ZMod L) × Fin d) × Bool)) :
    (𝕂).fermionicTerm (fun _ ↦ parity ℂ) (KogutSusskind.linkHoppingSwap hypercubicPlaquetteSwap i) =
      star ((𝕂).fermionicTerm (fun _ ↦ parity ℂ) i) := by
  refine KogutSusskind.fermionicTerm_linkHoppingSwap _ _ _ _ _ _ _ _ _ (fun e ↦ ?_)
    (fun v ↦ ?_) (hypercubicCoupling_swap lamB) (wilsonLoop_hypercubicPlaquetteSwap c hL)
    (fun _ ↦ rfl) (fun e ↦ ?_) i
  · change star ((𝕊).linkEmb e (lamE • elec)) = _
    rw [map_smul, star_smul, hlamE]
    exact congrArg _ (GroupElement.conjTranspose_matrixSystem_linkEmb _ _ e helecH)
  · change star ((𝕊).matterEmb v ((m * hypercubicStaggeredSign hL v) • number ℂ)) = _
    have hs : star (m * hypercubicStaggeredSign hL v) = m * hypercubicStaggeredSign hL v := by
      rw [star_mul', hm, hypercubicStaggeredSign]
      split_ifs <;> simp
    rw [map_smul, star_smul, hs]
    exact congrArg _ (GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
      cases o <;> simp)
  · exact conjTranspose_fermionHopping_link (isGroupElementBasis_hypercubic c hL)
      (isLinkDiagonal_hypercubic c hL) (charRep_mem_unitaryGroup c)
      (isSelfAdjointString_hypercubic c hL) (isAdjointMatter_hypercubic c hL) e

include hlamE hm helecH in
/-- **The electric term of the model is Hermitian**, for real `λ_E` and a Hermitian `Π`. -/
theorem isHermitian_electric_hypercubic : ((𝕊).electric (𝕂).electric).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint, GaugeSystem.electric]
  exact isSelfAdjoint_sum _ fun e _ ↦
    (fermionicTerm_hypercubicSwap c hL elec helec lamE lamB lamGM m hlamE hm helecH (.inl e)).symm

include hlamE hm helecH in
/-- **The mass term of the model is Hermitian**, for real `M`. -/
theorem isHermitian_mass_hypercubic :
    (∑ v, (𝕊).matterEmb v ((𝕂).mass v)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint]
  exact isSelfAdjoint_sum _ fun v _ ↦
    (fermionicTerm_hypercubicSwap c hL elec helec lamE lamB lamGM m hlamE hm helecH
      (.inr (.inl v))).symm

omit [LinearOrder (Fin d → ZMod L)] in
/-- **The mass terms of the model** are `M (-1)^{Σ_i x_i} N_x`. arXiv:1804.02082, line 1131. -/
theorem mass_hypercubicModel (v : Fin d → ZMod L) :
    (𝕂).mass v = (m * hypercubicStaggeredSign hL v) • ((𝕊).matter v).number := by
  change (m * hypercubicStaggeredSign hL v) • number ℂ =
    (m * hypercubicStaggeredSign hL v) •
      (HardCoreBoson.matter (𝕜 := ℂ) c (hypercubicStaggeredCharge hL v)).number
  rw [matter_number]

omit [NeZero L] [LinearOrder (Fin d → ZMod L)] in
/-- The staggered mass `M (-1)^{Σ_i x_i}` has norm `‖M‖`. -/
theorem norm_mul_hypercubicStaggeredSign_le (v : Fin d → ZMod L) :
    ‖m * hypercubicStaggeredSign hL v‖ ≤ ‖m‖ := by
  rw [norm_mul, hypercubicStaggeredSign]
  split_ifs <;> simp

omit [LinearOrder (Fin d → ZMod L)] in
/-- Every electric term is bounded by the largest of them. -/
theorem norm_electric_le_iSup_hypercubic (e : (Fin d → ZMod L) × Fin d) :
    ‖(𝕊).linkEmb e ((𝕂).electric e)‖ ≤ ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖ :=
  le_ciSup (f := fun e ↦ ‖(𝕊).linkEmb e ((𝕂).electric e)‖) (Set.finite_range _).bddAbove e

omit [LinearOrder (Fin d → ZMod L)] in
/-- Every magnetic term is bounded by the largest of them. -/
theorem norm_magnetic_le_iSup_hypercubic (p : HypercubicPlaquetteIndex L d) :
    ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖ ≤
      ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖ :=
  le_ciSup (f := fun p ↦ ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖)
    (Set.finite_range _).bddAbove p

variable [Fact (1 < L)]

/-- The unitary bonds of the links of the hypercubic torus, with coupling `λ_GM`. -/
abbrev hypercubicBond (e : (Fin d → ZMod L) × Fin d) :
    UnitaryBond (Fin d → ZMod L) Unit (linkDiagonalAlgebra G ((Fin d → ZMod L) × Fin d)
      (HypercubicMatterConfig L d)) :=
  linkBond (hypercubicTorus L d) (isGroupElementBasis_hypercubic c hL)
    (isLinkDiagonal_hypercubic c hL) (charRep_mem_unitaryGroup c) hypercubic_src_ne_dst
    (fun _ ↦ lamGM) e

/-- **The bonds of the model are unitary bonds**: the bond of a link is
`λ_GM ψ†_x U(x, μ) ψ_{x+μ̂} + h.c.`. arXiv:1804.02082, lines 395–401. -/
theorem bondTerm_hypercubicModel (e : (Fin d → ZMod L) × Fin d) :
    (𝕂).bondTerm (fun _ ↦ parity ℂ) Prod.fst e =
      (𝕊).unitaryBondTerm (fun _ ↦ parity ℂ) (hypercubicBond c hL lamGM e) :=
  (KogutSusskind.bondTerm_linkHopping _ _ _ _ _ _ _ _ e).trans
    (gaugeMatterTerm_eq_unitaryBondTerm (isGroupElementBasis_hypercubic c hL)
      (isLinkDiagonal_hypercubic c hL) (charRep_mem_unitaryGroup c) hypercubic_src_ne_dst
      (fun _ ↦ lamGM) e)

/-- For `L > 2` the bonds of different links have different end points. -/
theorem eq_of_verts_hypercubicBond_eq (hL2 : 2 < L) {e e' : (Fin d → ZMod L) × Fin d}
    (h : (hypercubicBond c hL lamGM e).verts = (hypercubicBond c hL lamGM e').verts) : e = e' :=
  eq_of_hypercubic_pair_eq hL2 (by
    simpa only [verts_linkBond, Finset.coe_pair] using
      congrArg (fun s : Finset (Fin d → ZMod L) ↦ (s : Set (Fin d → ZMod L))) h)

end FiniteGroupFermion

end LGT

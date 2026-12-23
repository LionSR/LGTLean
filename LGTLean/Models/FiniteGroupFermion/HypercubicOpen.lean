/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Models.FiniteGroupFermion.TrotterSharp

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
three parts `H_B`, `H_E`, `H_M` are Hermitian for real `λ_E`, `M` and a Hermitian `Π`, and every
gauge–matter term is a unitary bond with coefficients the functions of the link configuration
(`LGT.Digital.linkBond`). The model on the periodic lattice is
`LGTLean.Models.FiniteGroupFermion.Hypercubic`.

**Scope restriction (finite groups, one-dimensional representation):** the source treats `U(1)`
and `SU(2)` with spinors in the defining representation; here the group is finite and the
representation a character (`d_U = 1`). Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.hypercubicOpenSystem` — the gauge system of the model.
* `LGT.FiniteGroupFermion.hypercubicOpenOrientedPlaquette` — the plaquettes in both orientations.
* `LGT.FiniteGroupFermion.hypercubicOpenModel` — the couplings of the Hamiltonian of the source.
* `LGT.FiniteGroupFermion.hypercubicOpenBond` — the unitary bonds of the links.

## Main results

* `LGT.FiniteGroupFermion.isHermitian_magnetic_hypercubicOpen`,
  `LGT.FiniteGroupFermion.isHermitian_electric_hypercubicOpen`,
  `LGT.FiniteGroupFermion.isHermitian_mass_hypercubicOpen` — the parts are Hermitian.
* `LGT.FiniteGroupFermion.bondTerm_hypercubicOpenModel` — the bonds are unitary bonds.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L d : ℕ}

/-- **The staggered background charge** on the open hypercubic lattice: `0` on the even vertices
and `1` on the odd ones. arXiv:1804.02082, lines 56 and 176–181. -/
def hypercubicOpenStaggeredCharge (v : Fin d → Fin L) : ℤ :=
  if hypercubicOpenParity v = 0 then 0 else 1

/-- The staggering sign `(-1)^{Σ_i x_i}` of `H_M`, arXiv:1804.02082, line 179. -/
def hypercubicOpenStaggeredSign (v : Fin d → Fin L) : ℂ :=
  if hypercubicOpenParity v = 0 then 1 else -1

variable (L d) in
/-- **The configurations of the matter** on the open hypercubic lattice: every vertex empty or
occupied. A definition rather than an abbreviation, as `LGT.FiniteGroupFermion.MatterConfig`. -/
def HypercubicOpenMatterConfig : Type :=
  (Fin d → Fin L) → Bool

instance : Fintype (HypercubicOpenMatterConfig L d) :=
  inferInstanceAs (Fintype ((Fin d → Fin L) → Bool))

instance : DecidableEq (HypercubicOpenMatterConfig L d) :=
  inferInstanceAs (DecidableEq ((Fin d → Fin L) → Bool))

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

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ)

/-- **The gauge system of the model on the open hypercubic lattice**: links in the group-element
basis and one fermionic mode with staggered charge at every vertex, written as matrices of the
configurations of the links and the matter. -/
abbrev hypercubicOpenSystem :
    GaugeSystem (hypercubicOpen L d) (charRep c) (fun _ ↦ Module.End ℂ (G →₀ ℂ))
      (fun _ ↦ Module.End ℂ (Bool →₀ ℂ))
      (Matrix ((HypercubicOpenLink L d → G) × HypercubicOpenMatterConfig L d)
        ((HypercubicOpenLink L d → G) × HypercubicOpenMatterConfig L d) ℂ) :=
  GroupElement.matrixSystem (hypercubicOpen L d) fun v ↦
    HardCoreBoson.matter c (hypercubicOpenStaggeredCharge v)

/-- The group-element projections `|g⟩⟨g|` of the links. -/
abbrev hypercubicOpenLinkProj (_ : HypercubicOpenLink L d) (g : G) : Module.End ℂ (G →₀ ℂ) :=
  diagEnd (Pi.single g (1 : ℂ))

/-- The links of the model are in the group-element basis. -/
theorem isGroupElementBasis_hypercubicOpen (e : HypercubicOpenLink L d) :
    ((hypercubicOpenSystem c).link e).IsGroupElementBasis (hypercubicOpenLinkProj e) :=
  GroupElement.isGroupElementBasis_gaugeLink _

/-- **The links of the model are diagonal in the group-element basis.** -/
theorem isLinkDiagonal_hypercubicOpen :
    IsLinkDiagonal (hypercubicOpenSystem (L := L) (d := d) c) hypercubicOpenLinkProj := fun e g ↦
  (GroupElement.matrixSystem_linkEmb_diagEnd _ _ e _).trans (by simp only [Pi.single_apply]; rfl)

/-- **Reversing the orientation of a plaquette conjugates its Wilson loop**: in the
group-element basis `W_{(x,ν,μ)} = W_{(x,μ,ν)}†`, since the holonomy of `(x, ν, μ)` is the
inverse of that of `(x, μ, ν)`. arXiv:1804.02082, `H_B` (line 155). -/
theorem wilsonLoop_hypercubicOpenPlaquetteSwap (p : HypercubicOpenPlaquetteIndex L d) :
    (hypercubicOpenSystem (L := L) (d := d) c).wilsonLoop
        (hypercubicOpenOrientedPlaquette (hypercubicOpenPlaquetteSwap p)).2 =
      star ((hypercubicOpenSystem (L := L) (d := d) c).wilsonLoop
        (hypercubicOpenOrientedPlaquette p).2) := by
  have hb := isGroupElementBasis_hypercubicOpen (L := L) (d := d) c
  have hd := isLinkDiagonal_hypercubicOpen (L := L) (d := d) c
  rw [star_eq_conjTranspose, conjTranspose_wilsonLoop hb hd (charRep_mem_unitaryGroup c),
    wilsonLoop_eq_diagonal hb hd, wilsonLoop_eq_diagonal hb hd]
  congr 1
  funext q
  rw [Lattice.Path.holonomy_reverse]
  exact congrArg (fun g ↦ (charRep c g).trace) (holonomy_hypercubicOpenPlaquette_swap _ _)

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)

/-- **The Hamiltonian of the source on the open hypercubic lattice**: the electric term `λ_E Π`
on every link, the staggered mass `M (-1)^{Σ_i x_i} ψ†ψ` on every vertex, the plaquettes in both
orientations with couplings `λ_B` and `λ̄_B`, and hopping `λ_GM ψ†_x U ψ_{x+μ̂}` along every link
and `λ̄_GM ψ†_{x+μ̂} U† ψ_x` back. arXiv:1804.02082, lines 150–188. -/
def hypercubicOpenModel :
    (hypercubicOpenSystem (L := L) (d := d) c).KogutSusskind (HypercubicOpenPlaquetteIndex L d)
      ((HypercubicOpenLink L d) × Bool) :=
  KogutSusskind.linkHopping (hypercubicOpenSystem (L := L) (d := d) c) (fun _ ↦ lamE • elec)
    (fun _ ↦ Subalgebra.smul_mem _ helec _)
    (fun v ↦ (m * hypercubicOpenStaggeredSign v) • number ℂ)
    (fun _ ↦ Subalgebra.smul_mem _ (number_mem_invariants c _) _) hypercubicOpenOrientedPlaquette
    (hypercubicOpenCoupling lamB) (fun _ ↦ lamGM) (fun _ ↦ star lamGM)

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => hypercubicOpenModel (L := L) (d := d) c elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => hypercubicOpenSystem (L := L) (d := d) c

/-- **The magnetic term of the model is Hermitian**: the two orientations of a plaquette carry
conjugate couplings and conjugate Wilson loops, `H_B = Σ_{x, μ < ν} (λ_B Tr U_□ + h.c.)`.
arXiv:1804.02082, `H_B` (line 155). -/
theorem isHermitian_magnetic_hypercubicOpen :
    (∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, star_sum]
  refine Fintype.sum_bijective hypercubicOpenPlaquetteSwap
    involutive_hypercubicOpenPlaquetteSwap.bijective _ _ fun p ↦ ?_
  change star (hypercubicOpenCoupling lamB p •
      (𝕊).wilsonLoop (hypercubicOpenOrientedPlaquette p).2) =
    hypercubicOpenCoupling lamB (hypercubicOpenPlaquetteSwap p) •
      (𝕊).wilsonLoop (hypercubicOpenOrientedPlaquette (hypercubicOpenPlaquetteSwap p)).2
  rw [star_smul, hypercubicOpenCoupling_swap, wilsonLoop_hypercubicOpenPlaquetteSwap]

/-- **The parity is self-adjoint** on the configuration matrices. -/
theorem isSelfAdjointString_hypercubicOpen :
    IsSelfAdjointString (hypercubicOpenSystem (L := L) (d := d) c) fun _ ↦ parity ℂ :=
  fun v ↦ GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
    cases o <;> simp

/-- **`ψ†_x` is the adjoint of `ψ_x`** on the configuration matrices. -/
theorem isAdjointMatter_hypercubicOpen :
    IsAdjointMatter (hypercubicOpenSystem (L := L) (d := d) c) :=
  fun v _ ↦ GroupElement.conjTranspose_matrixSystem_matterEmb _ _ v
    HardCoreBoson.create_single_apply_eq_star

variable [LinearOrder (Fin d → Fin L)] (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hlamE hm helecH in
/-- **Every term of the Hamiltonian is sent to its adjoint** by the involution exchanging the two
directions of every link and the two orientations of every plaquette, for real `λ_E`, `M` and a
Hermitian `Π`. arXiv:1804.02082, lines 150–188. -/
theorem fermionicTerm_hypercubicOpenSwap
    (i : (HypercubicOpenLink L d) ⊕ (Fin d → Fin L) ⊕ HypercubicOpenPlaquetteIndex L d ⊕
      ((HypercubicOpenLink L d) × Bool)) :
    (𝕂).fermionicTerm (fun _ ↦ parity ℂ)
        (KogutSusskind.linkHoppingSwap hypercubicOpenPlaquetteSwap i) =
      star ((𝕂).fermionicTerm (fun _ ↦ parity ℂ) i) := by
  refine KogutSusskind.fermionicTerm_linkHoppingSwap _ _ _ _ _ _ _ _ _ (fun e ↦ ?_)
    (fun v ↦ ?_) (hypercubicOpenCoupling_swap lamB) (wilsonLoop_hypercubicOpenPlaquetteSwap c)
    (fun _ ↦ rfl) (fun e ↦ ?_) i
  · change star ((𝕊).linkEmb e (lamE • elec)) = _
    rw [map_smul, star_smul, hlamE]
    exact congrArg _ (GroupElement.conjTranspose_matrixSystem_linkEmb _ _ e helecH)
  · change star ((𝕊).matterEmb v ((m * hypercubicOpenStaggeredSign v) • number ℂ)) = _
    have hs : star (m * hypercubicOpenStaggeredSign v) = m * hypercubicOpenStaggeredSign v := by
      rw [star_mul', hm, hypercubicOpenStaggeredSign]
      split_ifs <;> simp
    rw [map_smul, star_smul, hs]
    exact congrArg _ (GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
      cases o <;> simp)
  · exact conjTranspose_fermionHopping_link (isGroupElementBasis_hypercubicOpen (L := L) (d := d) c)
      (isLinkDiagonal_hypercubicOpen (L := L) (d := d) c) (charRep_mem_unitaryGroup c)
      (isSelfAdjointString_hypercubicOpen (L := L) (d := d) c)
      (isAdjointMatter_hypercubicOpen (L := L) (d := d) c) e

include hlamE hm helecH in
/-- **The electric term of the model is Hermitian**, for real `λ_E` and a Hermitian `Π`. -/
theorem isHermitian_electric_hypercubicOpen : ((𝕊).electric (𝕂).electric).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint, GaugeSystem.electric]
  exact isSelfAdjoint_sum _ fun e _ ↦
    (fermionicTerm_hypercubicOpenSwap c elec helec lamE lamB lamGM m hlamE hm helecH (.inl e)).symm

include hlamE hm helecH in
/-- **The mass term of the model is Hermitian**, for real `M`. -/
theorem isHermitian_mass_hypercubicOpen :
    (∑ v, (𝕊).matterEmb v ((𝕂).mass v)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint]
  exact isSelfAdjoint_sum _ fun v _ ↦
    (fermionicTerm_hypercubicOpenSwap c elec helec lamE lamB lamGM m hlamE hm helecH
      (.inr (.inl v))).symm

omit [LinearOrder (Fin d → Fin L)] in
/-- **The mass terms of the model** are `M (-1)^{Σ_i x_i} N_x`. arXiv:1804.02082, line 1131. -/
theorem mass_hypercubicOpenModel (v : Fin d → Fin L) :
    (𝕂).mass v = (m * hypercubicOpenStaggeredSign v) • ((𝕊).matter v).number := by
  change (m * hypercubicOpenStaggeredSign v) • number ℂ =
    (m * hypercubicOpenStaggeredSign v) •
      (HardCoreBoson.matter (𝕜 := ℂ) c (hypercubicOpenStaggeredCharge v)).number
  rw [matter_number]

omit [LinearOrder (Fin d → Fin L)] in
/-- The staggered mass `M (-1)^{Σ_i x_i}` has norm `‖M‖`. -/
theorem norm_mul_hypercubicOpenStaggeredSign_le (v : Fin d → Fin L) :
    ‖m * hypercubicOpenStaggeredSign v‖ ≤ ‖m‖ := by
  rw [norm_mul, hypercubicOpenStaggeredSign]
  split_ifs <;> simp

omit [LinearOrder (Fin d → Fin L)] in
/-- Every electric term is bounded by the largest of them. -/
theorem norm_electric_le_iSup_hypercubicOpen (e : HypercubicOpenLink L d) :
    ‖(𝕊).linkEmb e ((𝕂).electric e)‖ ≤ ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖ :=
  le_ciSup (f := fun e ↦ ‖(𝕊).linkEmb e ((𝕂).electric e)‖) (Set.finite_range _).bddAbove e

omit [LinearOrder (Fin d → Fin L)] in
/-- Every magnetic term is bounded by the largest of them. -/
theorem norm_magnetic_le_iSup_hypercubicOpen (p : HypercubicOpenPlaquetteIndex L d) :
    ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖ ≤
      ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖ :=
  le_ciSup (f := fun p ↦ ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖)
    (Set.finite_range _).bddAbove p

/-- The unitary bonds of the links of the open hypercubic lattice, with coupling `λ_GM`. -/
abbrev hypercubicOpenBond (e : HypercubicOpenLink L d) :
    UnitaryBond (Fin d → Fin L) Unit (linkDiagonalAlgebra G (HypercubicOpenLink L d)
      (HypercubicOpenMatterConfig L d)) :=
  linkBond (hypercubicOpen L d) (isGroupElementBasis_hypercubicOpen (L := L) (d := d) c)
    (isLinkDiagonal_hypercubicOpen (L := L) (d := d) c) (charRep_mem_unitaryGroup c)
    hypercubicOpen_src_ne_dst (fun _ ↦ lamGM) e

/-- **The bonds of the model are unitary bonds**: the bond of a link is
`λ_GM ψ†_x U(x, μ) ψ_{x+μ̂} + h.c.`. arXiv:1804.02082, lines 395–401. -/
theorem bondTerm_hypercubicOpenModel (e : HypercubicOpenLink L d) :
    (𝕂).bondTerm (fun _ ↦ parity ℂ) Prod.fst e =
      (𝕊).unitaryBondTerm (fun _ ↦ parity ℂ) (hypercubicOpenBond c lamGM e) :=
  (KogutSusskind.bondTerm_linkHopping _ _ _ _ _ _ _ _ e).trans
    (gaugeMatterTerm_eq_unitaryBondTerm (isGroupElementBasis_hypercubicOpen (L := L) (d := d) c)
      (isLinkDiagonal_hypercubicOpen (L := L) (d := d) c) (charRep_mem_unitaryGroup c)
      hypercubicOpen_src_ne_dst (fun _ ↦ lamGM) e)

/-- **The bonds of different links have different end points**, for every `L`.
arXiv:1804.02082, lines 395–401. -/
theorem eq_of_verts_hypercubicOpenBond_eq {e e' : HypercubicOpenLink L d}
    (h : (hypercubicOpenBond c lamGM e).verts = (hypercubicOpenBond c lamGM e').verts) :
    e = e' :=
  eq_of_hypercubicOpen_pair_eq (by
    have h' := congrArg (fun s : Finset (Fin d → Fin L) ↦ (s : Set (Fin d → Fin L))) h
    simpa only [verts_linkBond, Finset.coe_pair] using h')

end FiniteGroupFermion

end LGT

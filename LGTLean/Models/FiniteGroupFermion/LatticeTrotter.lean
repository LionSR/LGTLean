/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Lattice
import LGTLean.Reduction.Digital.TrotterBoundary

/-!
# The Trotter error of staggered fermions on a lattice with a parity

The first- and second-order Trotter errors of the model of
`LGTLean.Models.FiniteGroupFermion.Lattice` for the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` of
arXiv:1804.02082, `Trott` (line 560), on any finite lattice whose links join vertices of different
parity and are determined by their end points. Every gauge–matter term is a unitary bond
`λ_GM ψ†_x U_e ψ_y + h.c.` with coefficients the functions of the link configuration
(`LGT.FiniteGroupFermion.latticeBond`), so that the only constants are the largest norms `ε` and
`β` of the electric and magnetic terms, `|M|` and `|λ_GM|`.

* **For any classes of links**, the errors are bounded by the counts of the interacting terms
  (`LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_unitaryBond`,
  `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_vanishingNested`).
* **In closed form**, if the links of a class have no common end point, every plaquette has four
  links and every link lies in at most `r` plaquettes, the errors are at most a number of links
  times a coefficient (`LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_card_links`,
  `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_card_links`). On the hypercubic
  lattice `q = 2d` and `r = 4(d - 1)`, and these are the bounds `firstordertrott` and
  `secondordertrott` of the source.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, lines 536–586 and 1099–1182.

**Local fix (triples omitted by the source):** as in
`LGTLean.Reduction.Digital.TrotterSharpNested`, the second-order bound contains the triples
`[[H_E, H_{GM}], H_M]` and `[[H_B, H_E], H_{GM}]` that the source omits. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.latticeBond` — the unitary bonds of the links.

## Main results

* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_unitaryBond`,
  `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_vanishingNested`.
* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_card_links`,
  `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_card_links`.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E} (c : G →* ℂˣ) {par : V → ZMod 2}

/-- The number `4(d - 1)` of plaquette terms through a link of the hypercubic lattice, in the
reals, for `d ≠ 0`. arXiv:1804.02082, line 1160. -/
theorem cast_four_mul_sub_one (d : ℕ) :
    ((4 * (d - 1) : ℕ) : ℝ) = 4 * (d - 1) ∨ (d : ℝ) = 0 := by
  rcases d with _ | d <;> simp

omit [Fintype G] [DecidableEq G] in
/-- **The number operator of a site** `Σ_a ψ†_a ψ_a` is the occupation number `ψ† ψ` of the
two-state site. arXiv:1804.02082, line 1131. -/
theorem matter_number (s : ℤ) : (HardCoreBoson.matter (𝕜 := ℂ) c s).number = number ℂ :=
  ext_site fun o ↦ by cases o <;> simp [Matter.number, HardCoreBoson.matter, number_single]

/-- The unitary bonds of the links, with coupling `λ_GM`, on a lattice whose links join vertices
of different parity. -/
abbrev latticeBond (hpar : ∀ e, par (Λ.src e) ≠ par (Λ.dst e)) (lamGM : ℂ) (e : E) :
    UnitaryBond V Unit (linkDiagonalAlgebra G E (MatterConfig V)) :=
  linkBond Λ (S := latticeSystem Λ c par) isGroupElementBasis isLinkDiagonal
    (charRep_mem_unitaryGroup c) (fun e h ↦ hpar e (congrArg par h)) (fun _ ↦ lamGM) e

variable {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  (elec : Module.End ℂ (G →₀ ℂ)) (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants)
  {lamE : ℂ} (lamGM : ℂ) {m : ℂ}

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => latticeModel Λ c par plaq β elec helec lamE lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => latticeSystem Λ c par

set_option quotPrecheck false in
/-- The largest norm of an electric term. -/
local notation "ε₀" => ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖

set_option quotPrecheck false in
/-- The largest norm of a magnetic term. -/
local notation "β₀" => ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖

omit [Fintype P] in
/-- **The mass terms of the model** are `M (-1)^{π(x)} N_x`. arXiv:1804.02082, line 1131. -/
theorem mass_latticeModel (v : V) :
    (𝕂).mass v = (m * staggeredSign par v) • ((𝕊).matter v).number := by
  change (m * staggeredSign par v) • number ℂ =
    (m * staggeredSign par v) • (HardCoreBoson.matter (𝕜 := ℂ) c (staggeredCharge par v)).number
  rw [matter_number]

omit [Fintype P] in
/-- The link of the bond of a link is the link itself, arXiv:1804.02082, `H_GM` (line 186). -/
theorem bondLinks_latticeModel (l : E) : (𝕂).bondLinks Prod.fst l = {l} := by
  ext e
  simp [KogutSusskind.bondLinks, latticeModel, KogutSusskind.linkHopping, Lattice.Path.links]

variable [LinearOrder V]

omit [Fintype P] in
/-- The end points of the bond of a link are the end points of the link, arXiv:1804.02082,
`H_GM` (line 186). -/
theorem bondVertices_latticeModel (l : E) :
    (𝕂).bondVertices Prod.fst l = {Λ.src l, Λ.dst l} := by
  ext v
  simp [KogutSusskind.bondVertices, latticeModel, KogutSusskind.linkHopping]
  tauto

variable (hpar : ∀ e, par (Λ.src e) ≠ par (Λ.dst e))

omit [Fintype P] in
/-- **The bonds of the model are unitary bonds**: the bond of a link is
`λ_GM ψ†_x U_e ψ_y + h.c.`. arXiv:1804.02082, lines 395–401. -/
theorem bondTerm_latticeModel (e : E) :
    (𝕂).bondTerm (fun _ ↦ parity ℂ) Prod.fst e =
      (𝕊).unitaryBondTerm (fun _ ↦ parity ℂ) (latticeBond c hpar lamGM e) :=
  (KogutSusskind.bondTerm_linkHopping _ _ _ _ _ _ _ _ e).trans
    (gaugeMatterTerm_eq_unitaryBondTerm isGroupElementBasis isLinkDiagonal
      (charRep_mem_unitaryGroup c) (fun e h ↦ hpar e (congrArg par h)) (fun _ ↦ lamGM) e)

variable (hends : ∀ e e', ({Λ.src e, Λ.dst e} : Set V) = {Λ.src e', Λ.dst e'} → e = e')
include hends

/-- The bonds of different links have different end points. -/
theorem eq_of_verts_latticeBond_eq {e e' : E}
    (h : (latticeBond c hpar lamGM e).verts = (latticeBond c hpar lamGM e').verts) : e = e' :=
  hends e e' (by
    simpa only [verts_linkBond, Finset.coe_pair] using congrArg (fun s : Finset V ↦ (s : Set V)) h)

variable {ρ : P → P} (hρ : IsPlaquetteReversal G plaq β ρ) (hlamE : star lamE = lamE)
  (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hpar hρ hlamE hm helecH in
/-- **The first-order Trotter error of the model, with the local constants of the source**:
`N` steps of time `t/N` of the product formula `e^{-iH_B t/N} e^{-iH_E t/N} e^{-iH_M t/N}
Π_i e^{-iH_{GM,i} t/N}` differ from `e^{-iHt}` by at most `t²/(2N)` times
`2εβ #(link, plaquette) + 2 λ_GM ε #(bond, link) + 2 M λ_GM #links + λ_GM² #(meeting pairs)`,
with `ε` and `β` the largest norms of the electric and magnetic terms: the constants of
arXiv:1804.02082, lines 1120, 1136 and 1143, with `d_U = 1`, for real `λ_E` and `M` and a
Hermitian electric operator. -/
theorem norm_exp_sub_trotter_le_unitaryBond {q : ℕ} (cls : E → Fin q) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.lieEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _).reverse t N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * ε₀ * β₀ * ∑ e, ((univ.filter fun p ↦ e ∈ ((𝕂).plaquette p).2.links).card : ℝ) +
          2 * (‖lamGM‖ * 1) * ε₀ * ∑ l, (((𝕂).bondLinks Prod.fst l).card : ℝ) +
          2 * ‖m‖ * ‖lamGM‖ * 1 * Fintype.card E +
          ‖lamGM‖ ^ 2 * 1 * ∑ l, ((univ.filter fun l' ↦
            cls l < cls l' ∧ (𝕂).BondsMeet Prod.fst l l').card : ℝ)) := by
  have h := KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond (K := 𝕂)
    (grp := Prod.fst) (fun v ↦ isJWString_parity c _) (fun v ↦ isCAR c _)
    (star_jwAnnihilation isSelfAdjointString isAdjointMatter)
    (isCoefficientAlgebra_linkDiagonalAlgebra isLinkDiagonal)
    (mass_latticeModel c elec helec lamGM) (latticeBond c hpar lamGM)
    (bondTerm_latticeModel c elec helec lamGM hpar)
    (fun _ _ ↦ eq_of_verts_latticeBond_eq c lamGM hpar hends) cls
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis isGroupElementBasis)
    (isHermitian_magnetic c elec helec lamGM hρ)
    (isHermitian_electric c elec helec lamGM hlamE helecH)
    (isHermitian_mass c elec helec lamGM hm) (le_ciSup (Set.finite_range _).bddAbove)
    (le_ciSup (Set.finite_range _).bddAbove) (norm_mul_staggeredSign_le par m)
    (lam := ‖lamGM‖) (fun _ ↦ le_rfl) t hN
  rwa [Fintype.card_unit, Nat.cast_one] at h

include hpar hρ hlamE hm helecH in
/-- **The second-order Trotter error of the model, with the nested commutators of the source**:
`N` steps of time `t/N` of the symmetric product formula differ from `e^{-iHt}` by at most
`|t|³/(12N²)` times the sum over the triples of interacting terms of the weights
`vanishingNestedWeight β ε ‖M‖ ‖λ_GM‖ 1`: `‖λ_GM‖³` for three links (arXiv:1804.02082,
line 1171), `‖M‖ ‖λ_GM‖²` and `2 ‖M‖ ‖λ_GM‖²` for a mass and two links (line 1163), `‖M‖² ‖λ_GM‖`
for two masses and a link (line 1164), zero for the triples of commuting nested commutators
(lines 1160 and 1171), and `4 w_a w_b w_c` with `w = β, ε, ‖λ_GM‖` otherwise (lines 1157–1162),
with `ε` and `β` the largest norms of the electric and magnetic terms. For real `λ_E` and `M` and
a Hermitian electric operator. -/
theorem norm_exp_sub_symmetricTrotter_le_vanishingNested {q : ℕ} (cls : E → Fin q) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.strangEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) *
        ProductFormula.nestedCommutatorSum (KogutSusskind.splitGroup cls)
          ((𝕂).TermsInteract Prod.fst)
          (KogutSusskind.vanishingNestedWeight (fun p ↦ (plaq p).2.links)
            ((𝕂).bondVertices Prod.fst) β₀ ε₀ ‖m‖ ‖lamGM‖ 1) := by
  have h := KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested (K := 𝕂)
    (grp := Prod.fst) (fun v ↦ isJWString_parity c _) (fun v ↦ isCAR c _)
    (star_jwAnnihilation isSelfAdjointString isAdjointMatter)
    (isCoefficientAlgebra_linkDiagonalAlgebra isLinkDiagonal)
    (mass_latticeModel c elec helec lamGM) (latticeBond c hpar lamGM)
    (bondTerm_latticeModel c elec helec lamGM hpar)
    (fun _ _ ↦ eq_of_verts_latticeBond_eq c lamGM hpar hends) cls
    (UnitaryBond.inter_nonempty_of_coloring par hpar)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis isGroupElementBasis)
    (isHermitian_magnetic c elec helec lamGM hρ)
    (isHermitian_electric c elec helec lamGM hlamE helecH)
    (isHermitian_mass c elec helec lamGM hm) (le_ciSup (Set.finite_range _).bddAbove)
    (le_ciSup (Set.finite_range _).bddAbove) (norm_mul_staggeredSign_le par m)
    (lam := ‖lamGM‖) (fun _ ↦ le_rfl) t hN
  have hverts : (fun l ↦ (latticeBond c hpar lamGM l).verts) = (𝕂).bondVertices Prod.fst := by
    funext l
    ext v
    rw [bondVertices_latticeModel]
    simp [UnitaryBond.verts, linkBond]
  rw [hverts, Fintype.card_unit, Nat.cast_one] at h
  convert h <;> rfl

/-! ### The closed forms -/

variable {q : ℕ} {cls : E → Fin q}
  (hcls : ∀ v e e', (Λ.src e = v ∨ Λ.dst e = v) → (Λ.src e' = v ∨ Λ.dst e' = v) →
    cls e = cls e' → e = e')

omit [Fintype P] in
include hpar hcls in
/-- **The gauge–matter parts are matchings** when the links of one class have no common end point:
every vertex is an end point of at most one bond of each class, different bonds have different end
points, and three pairwise meeting bonds share an end point. arXiv:1804.02082, line 401. -/
theorem isMatchingSplittingLE_latticeModel :
    IsMatchingSplittingLE ((𝕂).bondVertices Prod.fst) cls where
  card_ends l := by
    rw [bondVertices_latticeModel]
    exact card_pair fun h ↦ hpar l (congrArg par h)
  ends_injective l l' h := by
    simp only [bondVertices_latticeModel] at h
    exact hends l l' (by simpa using congrArg (fun s : Finset V ↦ (s : Set V)) h)
  triangle l l' l'' h₁ h₂ h₃ := by
    have h := UnitaryBond.inter_nonempty_of_coloring (bond := latticeBond c hpar lamGM) par hpar
      l l' l''
    simp only [bondVertices_latticeModel, verts_linkBond, disjoint_left, Finset.Nonempty, mem_inter,
      mem_insert, mem_singleton] at h h₁ h₂ h₃ ⊢
    exact h h₁ h₂ h₃
  star_le v k := card_le_one.mpr fun l hl l' hl' ↦ by
    simp only [mem_filter, mem_univ, true_and, bondVertices_latticeModel, mem_insert,
      mem_singleton] at hl hl'
    exact hcls v l l' (hl.1.imp Eq.symm Eq.symm) (hl'.1.imp Eq.symm Eq.symm)
      (hl.2.trans hl'.2.symm)

omit [Fintype P] in
include hpar hcls in
/-- **The gauge–matter parts are perfect matchings on a regular lattice**: if moreover every
vertex is an end point of `q` links, it is an end point of exactly one link of each of the `q`
classes. arXiv:1804.02082, line 401. -/
theorem isMatchingSplitting_latticeModel
    (hdeg : ∀ v, (univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card = q) :
    IsMatchingSplitting ((𝕂).bondVertices Prod.fst) cls :=
  (isMatchingSplittingLE_latticeModel c elec helec lamGM hpar hends hcls).toPerfect fun v ↦ by
    rw [← hdeg v]
    congr 1
    ext l
    simp only [mem_filter, mem_univ, true_and, bondVertices_latticeModel, mem_insert,
      mem_singleton, eq_comm]

variable {r : ℕ} (hr : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ r)

include hpar hρ hlamE hm helecH hcls hr in
/-- **The first-order Trotter error of the model in closed form**: if the links of each of the `q`
classes have no common end point and every link lies in at most `r` plaquettes, then
`‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (r ε β + λ_GM ε + M λ_GM + (q - 1)/2 λ_GM²)`, with `ε` and `β`
the largest norms of the electric and magnetic terms. This is `firstordertrott` of
arXiv:1804.02082 (lines 567–573) for `d_U = 1`, with `q = 2d`, `r = 4(d - 1)` and the
gauge–matter constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`. -/
theorem norm_exp_sub_trotter_le_card_links (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.lieEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _).reverse t N‖ ≤
      t ^ 2 * Fintype.card E / N *
        (r * ε₀ * β₀ + ‖lamGM‖ * ε₀ + ‖m‖ * ‖lamGM‖ + (q - 1) / 2 * ‖lamGM‖ ^ 2) := by
  refine (norm_exp_sub_trotter_le_unitaryBond c elec helec lamGM hpar hends hρ hlamE hm helecH cls
    t hN).trans ?_
  have hbl := bondLinks_latticeModel (Λ := Λ) (par := par) (plaq := plaq) (β := β) (lamE := lamE)
    (m := m) c elec helec lamGM
  have hmeet := KogutSusskind.sum_card_meet_lt_le (𝕂) Prod.fst cls hbl
    (by convert isMatchingSplittingLE_latticeModel c elec helec lamGM hpar hends hcls)
  have hP : ∑ e, ((univ.filter fun p ↦ e ∈ ((𝕂).plaquette p).2.links).card : ℝ) ≤
      Fintype.card E * r :=
    (sum_le_sum fun e _ ↦ Nat.cast_le.mpr (hr e)).trans_eq (by simp)
  rw [KogutSusskind.sum_card_bondLinks (𝕂) Prod.fst hbl]
  set b := β₀
  set e₀ := ε₀
  have hb : 0 ≤ b := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have he₀ : 0 ≤ e₀ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  refine (mul_le_mul_of_nonneg_left (add_le_add_three (add_le_add_left
    (mul_le_mul_of_nonneg_left hP (by positivity)) _) le_rfl
    (mul_le_mul_of_nonneg_left hmeet (by positivity))) (by positivity)).trans_eq ?_
  field_simp

include hpar hρ hlamE hm helecH hcls hr in
/-- **The second-order Trotter error of the model in closed form**: let the links of each of the
`q` classes have no common end point, the classes have `𝒩_links/q` links each or `q ≤ 2`, every
plaquette have four links and every link lie in at most `r` plaquettes. Then `N` steps of the
symmetric product formula differ from `e^{-iHt}` by at most `|t|³ 𝒩_links/(6N²) (8 r β ε²
+ 2 r β ε λ_GM + r² β² ε + 2 ε M λ_GM + 2 (2q - 1) ε λ_GM² + ε² λ_GM + 2q M λ_GM² + M² λ_GM
+ (q - 1)((2q - 1)/3 + 1/2) λ_GM³)`. With `q = 2d` and `r = 4(d - 1)` this is `secondordertrott`
of arXiv:1804.02082 (lines 579–586) for `d_U = 1`, with all its coefficients, plus the two
triples `2 r β ε λ_GM` and `2 ε M λ_GM` that the source omits (lines 1157–1182). -/
theorem norm_exp_sub_symmetricTrotter_le_card_links (hlinks : ∀ p, (plaq p).2.links.card = 4)
    (hq : (∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) ∨ q ≤ 2) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.strangEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _) t N‖ ≤
      |t| ^ 3 * Fintype.card E / (6 * N ^ 2) *
        (8 * r * β₀ * ε₀ ^ 2 + 2 * r * β₀ * ε₀ * ‖lamGM‖ + r ^ 2 * β₀ ^ 2 * ε₀ +
          2 * ε₀ * ‖m‖ * ‖lamGM‖ + 2 * (2 * q - 1) * ε₀ * ‖lamGM‖ ^ 2 + ε₀ ^ 2 * ‖lamGM‖ +
          2 * q * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (q - 1) * ((2 * q - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3) := by
  refine (norm_exp_sub_symmetricTrotter_le_vanishingNested c elec helec lamGM hpar hends hρ hlamE hm
    helecH cls t hN).trans ?_
  set b := β₀
  set e₀ := ε₀
  have hb : 0 ≤ b := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have he₀ : 0 ≤ e₀ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hle := KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le (𝕂) Prod.fst cls
    (β := b) he₀ (norm_nonneg m) (norm_nonneg lamGM) zero_le_one hlinks hr
    (bondLinks_latticeModel c elec helec lamGM)
    (by convert isMatchingSplittingLE_latticeModel c elec helec lamGM hpar hends hcls) hq
  have hP : (Fintype.card P : ℝ) * 4 ≤ Fintype.card E * r := by
    rw [mul_comm, ← KogutSusskind.sum_card_filter_mem_links (𝕂) hlinks]
    exact (sum_le_sum fun e _ ↦ Nat.cast_le.mpr (hr e)).trans_eq (by simp)
  have hP' := mul_le_mul_of_nonneg_right hP
    (by positivity : 0 ≤ 16 * b * e₀ ^ 2 + 4 * b * e₀ * ‖lamGM‖ + 2 * r * b ^ 2 * e₀)
  calc _ ≤ |t| ^ 3 / (12 * N ^ 2) * (2 * Fintype.card E *
        (8 * r * b * e₀ ^ 2 + 2 * r * b * e₀ * ‖lamGM‖ + r ^ 2 * b ^ 2 * e₀ +
          2 * e₀ * ‖m‖ * ‖lamGM‖ + 2 * (2 * q - 1) * e₀ * ‖lamGM‖ ^ 2 + e₀ ^ 2 * ‖lamGM‖ +
          2 * q * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (q - 1) * ((2 * q - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3)) := by
        gcongr
        refine le_trans ?_ (hle.trans ?_)
        · exact le_of_eq (by congr!)
        · linarith
    _ = _ := by
      field_simp
      ring

end FiniteGroupFermion

end LGT

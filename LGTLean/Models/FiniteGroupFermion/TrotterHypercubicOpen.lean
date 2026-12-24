/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.HypercubicOpen
import LGTLean.Reduction.Digital.TrotterBoundaryPairs

/-!
# The Trotter bounds on the open hypercubic lattice in closed form

For the model of `LGTLean.Models.FiniteGroupFermion.HypercubicOpen` on the hypercubic lattice
`{0, …, L - 1}^d` with open boundary conditions, the lattice of arXiv:1804.02082 with
`𝒩_links = d (L - 1) L^{d-1}` links (line 587), and the `2d` gauge–matter parts of the source
(the links of one direction starting at even or at odd vertices, line 401 and `Trott`,
line 560, in any order), the bounds of `LGTLean.Reduction.Digital.TrotterBoundary` and
`LGTLean.Reduction.Digital.TrotterBoundaryPairs` evaluate in closed form, for every `d` and `L`:
every plaquette has four links, every link lies in at most `4(d - 1)` plaquette terms, so that
there are at most `(d - 1) 𝒩_links` plaquette terms, and the `2d` classes of links are matchings.

* First order (`LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubicOpen`):
  `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + d_U (λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²))`,
  `firstordertrott` (lines 567–573) with the corrected gauge–matter constant
  `(2d - 1)/2` in place of the printed `(2d - 1)/4`.
* Second order (`LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubicOpen`):
  `‖e^{-iHt} - 𝒰_{2,N}(t)‖ ≤ |t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM d_U
  + 16 (d - 1) β² ε) + 2(4d - 1) ε λ_GM² d_U² + d_U (2 ε M λ_GM + ε² λ_GM + 4d M λ_GM²
  + M² λ_GM + (2d - 1)((4d - 1)/3 + 1/2) λ_GM³))`, `secondordertrott` (lines 579–586) with
  every printed coefficient, plus the triples `8(d - 1) β ε λ_GM d_U` and `2 ε M λ_GM d_U` that
  the source omits (lines 1157–1164) and which do not vanish.

Here `ε` and `β` are the largest norms of the electric and the magnetic terms
(`λ_E max_j |f(j)|` and `λ_B d_U` in the source,
`LGT.FiniteGroupFermion.norm_magnetic_hypercubicOpen_le`), and `M`, `λ_GM` the norms of the mass
and of the coupling. The bracket for `d_U = 1` is that of
`LGTLean.Models.FiniteGroupFermion.TrotterHypercubic` on the torus, with
`𝒩_links = d (L - 1) L^{d-1}` in place of `d L^d`.

For `d ≥ 2` or `L` odd the `2d` classes have `𝒩_links/(2d)` links each
(`LGT.FiniteGroupFermion.two_mul_mul_card_filter_hypercubicOpenClass`). The remaining case is
the open chain, `d = 1` with `L` even, where the class of even sources has `L/2` links and that
of odd sources `L/2 - 1`. Counted per bond, with the larger class first, the meeting pairs number
at most `L` and the triples of three bonds at most `3L`, above the per-link form
`𝒩_links = L - 1` and `3(L - 1)`. Counted as pairs, the meeting pairs of bonds in different
classes number at most `𝒩_links (2d - 1)` for any sizes and order of the classes, and for at most
two classes each pair carries at most three triples; on the chain there are `L - 2` pairs and at
most `3(L - 2)` triples. At `d = 1` there are no plaquettes, and for `d_U = 1` the bracket is
`ε λ_GM + M λ_GM + λ_GM²/2` at first order and
`2 ε M λ_GM + 6 ε λ_GM² + ε² λ_GM + 4 M λ_GM² + M² λ_GM + 3/2 λ_GM³` at second order, times
`𝒩_links = L - 1`.

The order of the classes. The sequence of the source (`sequence`, lines 520–522),
`W_τ = W_M W_E W_{GM,3o} W_{GM,2o} W_{GM,1o} W_{GM,3e} W_{GM,2e} W_{GM,1e} W_B`, read as the
product `∏_j e^{-iH_j t/N}` of the first-order formula (lines 531–533), places the classes of odd
sources before those of even sources; at `d = 1`, `L` even this is the smaller class first. The
bounds do not depend on the order, so no hypothesis on it is stated.

**Local fix (constants of the nested commutators):** the second-order bound contains the
triples `β ε λ` and `ε M λ` that the source omits, and the first-order constant of `λ_GM²` is
twice the printed one. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

The bounds hold for a finite gauge group and a unitary representation of any dimension `d_U`, the
setting of the source: its error bounds assume a finite group or a truncation of the link space
(line 574), and its truncation is by group-element states (line 592).

## Main results

* `LGT.FiniteGroupFermion.two_mul_mul_card_filter_hypercubicOpenClass` — for `d ≥ 2` or `L`
  odd, every class has `𝒩_links/(2d)` links.
* `LGT.FiniteGroupFermion.isMatchingSplittingLE_hypercubicOpenModel` — the `2d` parts are
  matchings.
* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubicOpen` — the first-order bound.
* `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubicOpen` — the second-order
  bound.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open GaugeSystem Digital FermionFock

variable {L d : ℕ}

/-- **The open hypercubic lattice has `𝒩_links = d (L - 1) L^{d-1}` links**, arXiv:1804.02082,
line 587. -/
theorem card_links_hypercubicOpen :
    (Fintype.card (HypercubicOpenLink L d) : ℝ) = ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) := by
  rw [card_hypercubicOpenLink, mul_assoc]

/-- **The `2d` gauge–matter parts have `𝒩_links/(2d)` links each**, for `d ≥ 2` or `L` odd:
for classes `cls` with the link sets of arXiv:1804.02082 (the links of one direction starting at
even or at odd vertices, line 401), `2d` times the number of links of a class is `𝒩_links`.
The factor `𝒩_links/(2d)` of lines 1120 and 1171. -/
theorem two_mul_mul_card_filter_hypercubicOpenClass (hdL : 2 ≤ d ∨ Odd L)
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.1.2 = e'.1.2 ∧ hypercubicOpenParity e.1.1 = hypercubicOpenParity e'.1.1)
    (k : Fin (2 * d)) :
    2 * d * (univ.filter fun l ↦ cls l = k).card = Fintype.card (HypercubicOpenLink L d) := by
  have hle : ∀ k, 2 * (univ.filter fun l ↦ cls l = k).card ≤ (L - 1) * L ^ (d - 1) := by
    intro k
    by_cases h : ∃ l, cls l = k
    · obtain ⟨l₀, rfl⟩ := h
      rw [← two_mul_card_hypercubicOpenLink_dir_parity hdL l₀.1.2
        (hypercubicOpenParity l₀.1.1)]
      refine le_of_eq (congrArg _ (congrArg _ (Finset.filter_congr fun l _ ↦ hcls l l₀)))
    · simp only [not_exists] at h
      rw [Finset.filter_false_of_mem fun l _ ↦ h l]
      simp
  have hsum : ∑ k, 2 * (univ.filter fun l ↦ cls l = k).card =
      ∑ _k : Fin (2 * d), (L - 1) * L ^ (d - 1) := by
    rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise fun l _ ↦ mem_univ (cls l),
      Finset.card_univ, card_hypercubicOpenLink, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have heq := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle k).mp hsum k (mem_univ k)
  rw [card_hypercubicOpenLink, ← heq]
  ring

/-- **The plaquette terms through the links number at most `4(d - 1) 𝒩_links`**, in the reals;
the count of the `[[B_p, E_e], ·]` triples of arXiv:1804.02082, lines 1159–1160. -/
theorem sum_card_filter_mem_links_hypercubicOpenPlaquette_le :
    ∑ e, ((univ.filter fun p ↦ e ∈ (hypercubicOpenPlaquette (L := L) (d := d) p).links).card :
        ℝ) ≤ (Fintype.card (HypercubicOpenLink L d) : ℝ) * (4 * ((d : ℝ) - 1)) := by
  refine (Finset.sum_le_sum fun e _ ↦ (Nat.cast_le (α := ℝ)).mpr
    (card_filter_mem_links_hypercubicOpenPlaquette_le e)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub hd]
    push_cast
    ring

/-- **There are at most `(d - 1) 𝒩_links` plaquette terms**, against the
`d (d - 1)(L - 1)² L^{d-2}` of the open lattice: four links on every plaquette, each in at most
`4(d - 1)` plaquette terms. arXiv:1804.02082, `H_B` (line 155) and line 1160. -/
theorem card_plaquettes_hypercubicOpen_le :
    (Fintype.card (HypercubicOpenPlaquetteIndex L d) : ℝ) ≤
      ((d : ℝ) - 1) * Fintype.card (HypercubicOpenLink L d) := by
  have h := sum_card_filter_mem_links_hypercubicOpenPlaquette_le (L := L) (d := d)
  have h4 : ∑ e, ((univ.filter fun p ↦
      e ∈ (hypercubicOpenPlaquette (L := L) (d := d) p).links).card : ℝ) =
        4 * Fintype.card (HypercubicOpenPlaquetteIndex L d) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, card_links_hypercubicOpenPlaquette,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring
  rw [h4] at h
  linarith

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [LinearOrder n] (D : G →* Matrix n n ℂ)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink D).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (Fin d → Fin L)]

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => hypercubicOpenModel (L := L) (d := d) D elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => hypercubicOpenSystem (L := L) (d := d) D

omit [LinearOrder (Fin d → Fin L)] in
/-- The links of a plaquette term of the model are those of its square, arXiv:1804.02082,
`H_B` (line 155). -/
theorem links_plaquette_hypercubicOpenModel (p : HypercubicOpenPlaquetteIndex L d) :
    ((𝕂).plaquette p).2.links = (hypercubicOpenPlaquette p).links :=
  rfl

omit [LinearOrder (Fin d → Fin L)] in
/-- The link of the bond of a link is the link itself, arXiv:1804.02082, `H_GM` (line 186). -/
theorem bondLinks_hypercubicOpenModel (l : HypercubicOpenLink L d) :
    (𝕂).bondLinks Prod.fst l = {l} := by
  ext e
  simp [KogutSusskind.bondLinks, hypercubicOpenModel, KogutSusskind.linkHopping,
    Lattice.Path.links]

/-- The end points of the bond of a link are the end points of the link, arXiv:1804.02082,
`H_GM` (line 186). -/
theorem bondVertices_hypercubicOpenModel (l : HypercubicOpenLink L d) :
    (𝕂).bondVertices Prod.fst l = {(hypercubicOpen L d).src l, (hypercubicOpen L d).dst l} := by
  ext v
  simp [KogutSusskind.bondVertices, hypercubicOpenModel, KogutSusskind.linkHopping]
  tauto

omit [LinearOrder (Fin d → Fin L)] in
/-- **Every plaquette term of the model has four links**, arXiv:1804.02082, `H_B` (line 155). -/
theorem card_links_plaquette_hypercubicOpenModel (p : HypercubicOpenPlaquetteIndex L d) :
    ((𝕂).plaquette p).2.links.card = 4 := by
  rw [links_plaquette_hypercubicOpenModel]
  exact card_links_hypercubicOpenPlaquette p

omit [LinearOrder (Fin d → Fin L)] in
/-- **Every link of the model lies in at most `4(d - 1)` plaquette terms**: the `4(d - 1)`
plaquette terms through a link of arXiv:1804.02082, line 1160, fewer at the boundary. -/
theorem card_filter_mem_links_plaquette_hypercubicOpenModel_le (e : HypercubicOpenLink L d) :
    (univ.filter fun p ↦ e ∈ ((𝕂).plaquette p).2.links).card ≤ 4 * (d - 1) :=
  card_filter_mem_links_hypercubicOpenPlaquette_le e

/-- The end points of the unitary bond of a link are the end points of its bond term. -/
theorem verts_hypercubicOpenBond_eq_bondVertices
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    (fun l ↦ (hypercubicOpenBond D lamGM hD l).verts) = (𝕂).bondVertices Prod.fst := by
  funext l
  ext v
  rw [bondVertices_hypercubicOpenModel]
  simp [UnitaryBond.verts, linkBond]

/-- **The gauge–matter parts of the source are matchings of the open hypercubic lattice**: for
classes `cls` with the link sets of the source (the links of one direction starting at even or at
odd vertices, arXiv:1804.02082, line 401), every vertex is an end point of at most one bond of
each of the `2d` classes, different bonds have different end points, and three pairwise meeting
bonds share an end point. -/
theorem isMatchingSplittingLE_hypercubicOpenModel
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.1.2 = e'.1.2 ∧ hypercubicOpenParity e.1.1 = hypercubicOpenParity e'.1.1) :
    IsMatchingSplittingLE ((𝕂).bondVertices Prod.fst) cls where
  card_ends l := by
    rw [bondVertices_hypercubicOpenModel]
    exact Finset.card_pair (hypercubicOpen_src_ne_dst l)
  ends_injective l l' h := by
    rw [bondVertices_hypercubicOpenModel, bondVertices_hypercubicOpenModel] at h
    have h' := congrArg (fun s : Finset (Fin d → Fin L) ↦ (s : Set (Fin d → Fin L))) h
    simp only [Finset.coe_pair] at h'
    exact eq_of_hypercubicOpen_pair_eq h'
  triangle l l' l'' h₁ h₂ h₃ := by
    let b (e : HypercubicOpenLink L d) :
        UnitaryBond (Fin d → Fin L) Unit (⊤ : StarSubalgebra ℂ ℂ) :=
      { src := (hypercubicOpen L d).src e
        dst := (hypercubicOpen L d).dst e
        coupling := 0
        mat := 1
        src_ne_dst := hypercubicOpen_src_ne_dst e
        mat_mem := fun _ _ ↦ StarSubalgebra.mem_top
        conjTranspose_mul_self := by simp
        mul_conjTranspose_self := by simp }
    have hb : ∀ e, (𝕂).bondVertices Prod.fst e = (b e).verts := fun e ↦ by
      ext v
      rw [bondVertices_hypercubicOpenModel]
      simp [UnitaryBond.verts, b]
    rw [hb, hb] at h₁ h₂ h₃
    rw [hb, hb, hb]
    convert UnitaryBond.inter_nonempty_of_coloring (bond := b) hypercubicOpenParity
      (fun e ↦ hypercubicOpenParity_src_ne_dst e) l l' l'' h₁ h₂ h₃
  star_le v k := by
    rw [Finset.card_le_one]
    intro l hl l' hl'
    simp only [mem_filter, mem_univ, true_and, bondVertices_hypercubicOpenModel, mem_insert,
      mem_singleton] at hl hl'
    obtain ⟨hdir, hpar⟩ := (hcls l l').mp (hl.2.trans hl'.2.symm)
    exact eq_of_hypercubicOpenParity_eq (hl.1.imp Eq.symm Eq.symm) (hl'.1.imp Eq.symm Eq.symm)
      hdir hpar

variable (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hlamE : star lamE = lamE)
  (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hD hlamE hm helecH in
/-- **The first-order Trotter error on the open hypercubic lattice in closed form, for every `d`
and `L`**: on `{0, …, L - 1}^d` with open boundary conditions and the `2d` gauge–matter parts of
the source in any order (line 401), `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β
+ d_U (λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²))` with `𝒩_links = d (L - 1) L^{d-1}` (line 587),
`ε` and `β` the largest norms of the electric and magnetic terms. This is `firstordertrott` of
arXiv:1804.02082 (lines 567–573), where `β = λ_B d_U`, with the gauge–matter constant
`(2d - 1)/2` in place of the printed `(2d - 1)/4`. For `d = 1` and `L` even the two classes have
`L/2` and `L/2 - 1` links; the meeting pairs, `L - 2` of them, are counted as pairs
(`KogutSusskind.sum_card_meet_lt_le`). -/
theorem norm_exp_sub_trotter_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.1.2 = e'.1.2 ∧ hypercubicOpenParity e.1.1 = hypercubicOpenParity e'.1.1) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ Colour.parityOp n)) -
        (NormedSpace.exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2) *
          NormedSpace.exp ((-Complex.I * (t / N : ℝ)) • (𝕊).electric (𝕂).electric) *
          NormedSpace.exp ((-Complex.I * (t / N : ℝ)) • ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
          (List.ofFn fun i ↦ NormedSpace.exp ((-Complex.I * (t / N : ℝ)) •
            (𝕂).gaugeMatter (fun _ ↦ Colour.parityOp n) Prod.fst cls i)).prod) ^ N‖ ≤
      t ^ 2 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / N *
        (4 * (d - 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) *
            (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) +
          ‖lamGM‖ * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * Fintype.card n +
          ‖m‖ * ‖lamGM‖ * Fintype.card n +
          (2 * d - 1) / 2 * ‖lamGM‖ ^ 2 * Fintype.card n) := by
  have h := KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond (K := 𝕂)
    (grp := Prod.fst) cls (fun v ↦ isJWString_basisMatter D _) (fun v ↦ isCAR_basisMatter D _)
    (star_jwAnnihilation (isSelfAdjointString_hypercubicOpen D)
      (isAdjointMatter_hypercubicOpen D))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal_hypercubicOpen D))
    (hypercubicOpenBond D lamGM hD)
    (bondTerm_hypercubicOpenModel D elec helec lamE lamB lamGM m hD)
    (fun _ _ h ↦ eq_of_verts_hypercubicOpenBond_eq D lamGM hD h)
    (mass_hypercubicOpenModel D elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis_hypercubicOpen D))
    (isHermitian_magnetic_hypercubicOpen D elec helec lamE lamB lamGM m hD)
    (isHermitian_electric_hypercubicOpen D elec helec lamE lamB lamGM m hD hlamE hm helecH)
    (isHermitian_mass_hypercubicOpen D elec helec lamE lamB lamGM m hD hlamE hm helecH)
    (norm_electric_le_iSup_hypercubicOpen D elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup_hypercubicOpen D elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_hypercubicOpenStaggeredSign_le m) (fun _ ↦ le_rfl)
    t hN
  have hP := sum_card_filter_mem_links_hypercubicOpenPlaquette_le (L := L) (d := d)
  have hmeet := KogutSusskind.sum_card_meet_lt_le (𝕂) Prod.fst cls
    (bondLinks_hypercubicOpenModel D elec helec lamE lamB lamGM m)
    (by convert isMatchingSplittingLE_hypercubicOpenModel D elec helec lamE lamB lamGM m hcls)
  rw [KogutSusskind.sum_card_bondLinks (𝕂) Prod.fst
      (bondLinks_hypercubicOpenModel D elec helec lamE lamB lamGM m)] at h
  rw [← card_links_hypercubicOpen]
  refine h.trans ?_
  set β := ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖
  set ε := ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖
  set E := (Fintype.card (HypercubicOpenLink L d) : ℝ)
  have hβ : 0 ≤ β := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hε : 0 ≤ ε := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hq : ((2 * d : ℕ) : ℝ) - 1 = 2 * d - 1 := by push_cast; ring
  rw [hq] at hmeet
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hA : 0 ≤ 2 * ε * β := mul_nonneg (mul_nonneg zero_le_two hε) hβ
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hP hA) le_rfl) le_rfl)
    (mul_le_mul_of_nonneg_left hmeet (by positivity))) (by positivity)).trans_eq ?_
  field_simp

include hD hlamE hm helecH in
/-- **The second-order Trotter error on the open hypercubic lattice with the constants of the
source, for every `d` and `L`**: on `{0, …, L - 1}^d` with open boundary conditions and the `2d`
gauge–matter parts of the source in any order (line 401), `N` steps of the symmetric product
formula differ from `e^{-iHt}` by at most `|t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM d_U
+ 16 (d - 1) β² ε) + 2(4d - 1) ε λ_GM² d_U² + d_U (2 ε M λ_GM + ε² λ_GM + 4d M λ_GM² + M² λ_GM
+ (2d - 1)((4d - 1)/3 + 1/2) λ_GM³))` with `𝒩_links = d (L - 1) L^{d-1}` (line 587). This is
`secondordertrott` of arXiv:1804.02082 (lines 579–586), where `β = λ_B d_U`, with all its
coefficients: `32(d - 1)` of `β ε²` and `16(d - 1)²` of `β² ε` (lines 1159–1160),
`2(2(2d - 1) + 1)` of `ε λ²` and `1` of `ε² λ` (lines 1161–1162), `4d` of `M λ²` and `1` of `M² λ`
(lines 1163–1164), `(2d - 1)((4d - 1)/3 + 1/2)` of `λ³` (lines 1171–1180), plus the two triples
`8(d - 1) β ε λ_GM d_U` and `2 ε M λ_GM d_U` that the source omits. For `d ≤ 1` the classes are
counted by meeting pairs, each carrying at most three triples of three bonds
(`KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le_of_le_two`); for `d ≥ 2` they have
`𝒩_links/(2d)` links each. -/
theorem norm_exp_sub_symmetricTrotter_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.1.2 = e'.1.2 ∧ hypercubicOpenParity e.1.1 = hypercubicOpenParity e'.1.1) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ Colour.parityOp n)) -
        (NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
            ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2) *
          NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) • (𝕊).electric (𝕂).electric) *
            NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
              ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
              (List.ofFn fun i ↦ NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                (𝕂).gaugeMatter (fun _ ↦ Colour.parityOp n) Prod.fst cls i)).prod *
          ((List.ofFn fun i ↦ NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
              (𝕂).gaugeMatter (fun _ ↦ Colour.parityOp n) Prod.fst cls i)).reverse.prod *
            NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
              ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
              NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) • (𝕊).electric (𝕂).electric) *
                NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                  ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2))) ^ N‖ ≤
      |t| ^ 3 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / (6 * N ^ 2) *
        ((d - 1) * (32 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
              (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ^ 2 +
            8 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
              (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ * Fintype.card n +
            16 * (d - 1) *
              (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) ^ 2 *
              (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖)) +
          2 * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖m‖ * ‖lamGM‖ * Fintype.card n +
          2 * (4 * d - 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ ^ 2 *
            Fintype.card n ^ 2 +
          (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ^ 2 * ‖lamGM‖ * Fintype.card n +
          4 * d * ‖m‖ * ‖lamGM‖ ^ 2 * Fintype.card n + ‖m‖ ^ 2 * ‖lamGM‖ * Fintype.card n +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3 * Fintype.card n) := by
  have h := KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested (K := 𝕂)
    (grp := Prod.fst) cls (fun v ↦ isJWString_basisMatter D _) (fun v ↦ isCAR_basisMatter D _)
    (star_jwAnnihilation (isSelfAdjointString_hypercubicOpen D)
      (isAdjointMatter_hypercubicOpen D))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal_hypercubicOpen D))
    (hypercubicOpenBond D lamGM hD)
    (bondTerm_hypercubicOpenModel D elec helec lamE lamB lamGM m hD)
    (fun _ _ h ↦ eq_of_verts_hypercubicOpenBond_eq D lamGM hD h)
    (fun l l' l'' ↦ UnitaryBond.inter_nonempty_of_coloring hypercubicOpenParity
      (fun e ↦ hypercubicOpenParity_src_ne_dst e) l l' l'')
    (mass_hypercubicOpenModel D elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis_hypercubicOpen D))
    (isHermitian_magnetic_hypercubicOpen D elec helec lamE lamB lamGM m hD)
    (isHermitian_electric_hypercubicOpen D elec helec lamE lamB lamGM m hD hlamE hm helecH)
    (isHermitian_mass_hypercubicOpen D elec helec lamE lamB lamGM m hD hlamE hm helecH)
    (norm_electric_le_iSup_hypercubicOpen D elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup_hypercubicOpen D elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_hypercubicOpenStaggeredSign_le m) (fun _ ↦ le_rfl)
    t hN
  set β := ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖
  set ε := ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖
  have hβ : 0 ≤ β := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hε : 0 ≤ ε := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hle := KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le_of_or (𝕂) Prod.fst cls
    hβ hε (norm_nonneg m) (norm_nonneg lamGM) (Nat.cast_nonneg (Fintype.card n))
    (card_links_plaquette_hypercubicOpenModel D elec helec lamE lamB lamGM m)
    (card_filter_mem_links_plaquette_hypercubicOpenModel_le D elec helec lamE lamB lamGM m)
    (bondLinks_hypercubicOpenModel D elec helec lamE lamB lamGM m)
    (by convert isMatchingSplittingLE_hypercubicOpenModel D elec helec lamE lamB lamGM m hcls)
    (by
      rcases Nat.lt_or_ge d 2 with hd | hd
      · exact Or.inr (by omega)
      · exact Or.inl (two_mul_mul_card_filter_hypercubicOpenClass (Or.inl hd) hcls))
  rw [verts_hypercubicOpenBond_eq_bondVertices D elec helec lamE lamB lamGM m hD] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (sub_nonneg.mp ?_))
  have hP := card_plaquettes_hypercubicOpen_le (L := L) (d := d)
  set P := (Fintype.card (HypercubicOpenPlaquetteIndex L d) : ℝ)
  have hE := card_links_hypercubicOpen (L := L) (d := d)
  set E := (Fintype.card (HypercubicOpenLink L d) : ℝ)
  rw [← hE]
  set δ := (Fintype.card n : ℝ)
  have hδ : 0 ≤ δ := Nat.cast_nonneg _
  have hρ : P * ((4 * (d - 1) : ℕ) : ℝ) ≤ 4 * ((d : ℝ) - 1) ^ 2 * E := by
    have hE0 : 0 ≤ E := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num
      positivity
    · rw [Nat.cast_mul, Nat.cast_sub hd]
      push_cast
      have hd1 : (0 : ℝ) ≤ d - 1 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hP hd1]
  have hsub : 0 ≤ (64 * β * ε ^ 2 + 16 * β * ε * ‖lamGM‖ * δ) * (((d : ℝ) - 1) * E - P) +
      8 * β ^ 2 * ε * (4 * ((d : ℝ) - 1) ^ 2 * E - P * ((4 * (d - 1) : ℕ) : ℝ)) := by
    have := norm_nonneg lamGM
    refine add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg ?_ (by linarith))
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hε
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have key : |t| ^ 3 * E / (6 * N ^ 2) *
        ((d - 1) * (32 * β * ε ^ 2 + 8 * β * ε * ‖lamGM‖ * δ + 16 * (d - 1) * β ^ 2 * ε) +
          2 * ε * ‖m‖ * ‖lamGM‖ * δ + 2 * (4 * d - 1) * ε * ‖lamGM‖ ^ 2 * δ ^ 2 +
          ε ^ 2 * ‖lamGM‖ * δ + 4 * d * ‖m‖ * ‖lamGM‖ ^ 2 * δ + ‖m‖ ^ 2 * ‖lamGM‖ * δ +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3 * δ) -
      |t| ^ 3 / (12 * N ^ 2) *
        (P * (64 * β * ε ^ 2 + 16 * β * ε * ‖lamGM‖ * δ +
            8 * ((4 * (d - 1) : ℕ) : ℝ) * β ^ 2 * ε) +
          E * (4 * ε * ‖m‖ * ‖lamGM‖ * δ + 4 * (2 * ((2 * d : ℕ) : ℝ) - 1) * ε * ‖lamGM‖ ^ 2 *
            δ ^ 2 + 2 * ε ^ 2 * ‖lamGM‖ * δ) +
          2 * E * (2 * ((2 * d : ℕ) : ℝ) * ‖m‖ * ‖lamGM‖ ^ 2 * δ + ‖m‖ ^ 2 * ‖lamGM‖ * δ) +
          2 * E * ((((2 * d : ℕ) : ℝ) - 1) * ((2 * ((2 * d : ℕ) : ℝ) - 1) / 3 + 1 / 2)) *
            ‖lamGM‖ ^ 3 * δ) =
      |t| ^ 3 / (12 * N ^ 2) *
        ((64 * β * ε ^ 2 + 16 * β * ε * ‖lamGM‖ * δ) * (((d : ℝ) - 1) * E - P) +
          8 * β ^ 2 * ε * (4 * ((d : ℝ) - 1) ^ 2 * E - P * ((4 * (d - 1) : ℕ) : ℝ))) := by
    push_cast
    field_simp
    ring
  rw [key]
  exact mul_nonneg (by positivity) hsub

end FiniteGroupFermion

end LGT

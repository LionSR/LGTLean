/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.TrotterHypercubicOpen
import LGTLean.Reduction.Digital.TrotterBoundaryPairs

/-!
# The Trotter bounds on the open hypercubic lattice for every `d` and `L`

The bounds of `LGTLean.Models.FiniteGroupFermion.TrotterHypercubicOpen` on `{0, …, L - 1}^d` with
open boundary conditions, the lattice of arXiv:1804.02082 with `𝒩_links = d (L - 1) L^{d-1}`
links (line 587), carry the hypothesis `2 ≤ d ∨ Odd L`, under which the `2d` gauge–matter classes
(the links of one direction starting at even or at odd vertices, line 401) have `𝒩_links/(2d)`
links each. Here the hypothesis is removed: the bounds hold for every `d` and `L`, with the
classes in any order.

The case it adds is the open chain, `d = 1` with `L` even, where the class of even sources has
`L/2` links and that of odd sources `L/2 - 1`. Counted per bond, with the larger class first, the
meeting pairs number at most `L` and the triples of three bonds at most `3L`, above the per-link
form `𝒩_links = L - 1` and `3(L - 1)`. Counted as pairs
(`LGTLean.Reduction.Digital.TrotterBoundaryPairs`), the meeting pairs of bonds in different
classes number at most `𝒩_links (2d - 1)` for any sizes and order of the classes, and for at most
two classes each pair carries at most three triples; on the chain there are `L - 2` pairs and at
most `3(L - 2)` triples.

The order of the classes. The sequence of the source (`sequence`, lines 520–522),
`W_τ = W_M W_E W_{GM,3o} W_{GM,2o} W_{GM,1o} W_{GM,3e} W_{GM,2e} W_{GM,1e} W_B`, read as the
product `∏_j e^{-iH_j t/N}` of the first-order formula (lines 531–533), places the classes of odd
sources before those of even sources; at `d = 1`, `L` even this is the smaller class first. The
bounds proved here do not depend on the order, so no hypothesis on it is stated.

* First order (`LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubicOpen_unrestricted`):
  `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²)`,
  `firstordertrott` (lines 567–573) with `d_U = 1` and the corrected constant `(2d - 1)/2`.
* Second order
  (`LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubicOpen_unrestricted`): the
  bound of `norm_exp_sub_symmetricTrotter_le_hypercubicOpen`, `secondordertrott`
  (lines 579–586) with `d_U = 1`, every printed coefficient and the two omitted triples.

At `d = 1` there are no plaquettes, the bracket is `ε λ_GM + M λ_GM + λ_GM²/2` at first order and
`2 ε M λ_GM + 6 ε λ_GM² + ε² λ_GM + 4 M λ_GM² + M² λ_GM + 3/2 λ_GM³` at second order, times
`𝒩_links = L - 1`.

**Local fix (constants of the nested commutators):** the second-order bound contains the
triples `β ε λ` and `ε M λ` that the source omits, and the first-order constant of `λ_GM²` is
twice the printed one. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

**Scope restriction (finite groups, one-dimensional representation):** the source states the
bounds for `U(1)` and `SU(2)` on a cubic lattice; here the group is finite and the
representation a character (`d_U = 1`). Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubicOpen_unrestricted` — the first-order
  bound.
* `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubicOpen_unrestricted` — the
  second-order bound.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L d : ℕ}

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (Fin d → Fin L)]

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => hypercubicOpenModel (L := L) (d := d) c elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => hypercubicOpenSystem (L := L) (d := d) c

variable (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hlamE hm helecH in
/-- **The first-order Trotter error on the open hypercubic lattice in closed form, for every `d`
and `L`**: on `{0, …, L - 1}^d` with open boundary conditions and the `2d` gauge–matter parts of
the source in any order (line 401), `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β
+ λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²)` with `𝒩_links = d (L - 1) L^{d-1}` (line 587), `ε` and
`β` the largest norms of the electric and magnetic terms. This is `firstordertrott` of
arXiv:1804.02082 (lines 567–573) for `d_U = 1`, with the gauge–matter constant `(2d - 1)/2` in
place of the printed `(2d - 1)/4`. For `d = 1` and `L` even the two classes have `L/2` and
`L/2 - 1` links; the meeting pairs, `L - 2` of them, are counted as pairs
(`KogutSusskind.sum_card_meet_lt_le_of_isMatchingSplittingLE`). -/
theorem norm_exp_sub_trotter_le_hypercubicOpen_unrestricted
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.1.2 = e'.1.2 ∧ hypercubicOpenParity e.1.1 = hypercubicOpenParity e'.1.1) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        (NormedSpace.exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2) *
          NormedSpace.exp ((-Complex.I * (t / N : ℝ)) • (𝕊).electric (𝕂).electric) *
          NormedSpace.exp ((-Complex.I * (t / N : ℝ)) • ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
          (List.ofFn fun i ↦ NormedSpace.exp ((-Complex.I * (t / N : ℝ)) •
            (𝕂).gaugeMatter (fun _ ↦ parity ℂ) Prod.fst cls i)).prod) ^ N‖ ≤
      t ^ 2 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / N *
        (4 * (d - 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) *
            (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) +
          ‖lamGM‖ * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) + ‖m‖ * ‖lamGM‖ +
          (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  have h := KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond (K := 𝕂)
    (grp := Prod.fst) cls (fun v ↦ isJWString_parity c _) (fun v ↦ isCAR c _)
    (star_jwAnnihilation (isSelfAdjointString_hypercubicOpen c)
      (isAdjointMatter_hypercubicOpen c))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal_hypercubicOpen c))
    (hypercubicOpenBond c lamGM) (bondTerm_hypercubicOpenModel c elec helec lamE lamB lamGM m)
    (fun _ _ h ↦ eq_of_verts_hypercubicOpenBond_eq c lamGM h)
    (mass_hypercubicOpenModel c elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis_hypercubicOpen c))
    (isHermitian_magnetic_hypercubicOpen c elec helec lamE lamB lamGM m)
    (isHermitian_electric_hypercubicOpen c elec helec lamE lamB lamGM m hlamE hm helecH)
    (isHermitian_mass_hypercubicOpen c elec helec lamE lamB lamGM m hlamE hm helecH)
    (norm_electric_le_iSup_hypercubicOpen c elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup_hypercubicOpen c elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_hypercubicOpenStaggeredSign_le m) (fun _ ↦ le_rfl)
    t hN
  have hP := sum_card_filter_mem_links_hypercubicOpenPlaquette_le (L := L) (d := d)
  have hmeet := KogutSusskind.sum_card_meet_lt_le_of_isMatchingSplittingLE (𝕂) Prod.fst cls
    (bondLinks_hypercubicOpenModel c elec helec lamE lamB lamGM m)
    (by convert isMatchingSplittingLE_hypercubicOpenModel c elec helec lamE lamB lamGM m hcls)
  rw [Fintype.card_unit, Nat.cast_one,
    KogutSusskind.sum_card_bondLinks (𝕂) Prod.fst
      (bondLinks_hypercubicOpenModel c elec helec lamE lamB lamGM m)] at h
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

include hlamE hm helecH in
/-- **The second-order Trotter error on the open hypercubic lattice with the constants of the
source, for every `d` and `L`**: on `{0, …, L - 1}^d` with open boundary conditions and the `2d`
gauge–matter parts of the source in any order (line 401), `N` steps of the symmetric product formula
differ from `e^{-iHt}` by at most `|t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM
+ 16 (d - 1) β² ε) + 2 ε M λ_GM + 2(4d - 1) ε λ_GM² + ε² λ_GM + 4d M λ_GM² + M² λ_GM
+ (2d - 1)((4d - 1)/3 + 1/2) λ_GM³)` with `𝒩_links = d (L - 1) L^{d-1}` (line 587). This is
`secondordertrott` of arXiv:1804.02082 (lines 579–586) for `d_U = 1`, with all its
coefficients: `32(d - 1)` of `β ε²` and `16(d - 1)²` of `β² ε` (lines 1159–1160),
`2(2(2d - 1) + 1)` of `ε λ²` and `1` of `ε² λ` (lines 1161–1162), `4d` of `M λ²` and `1` of `M² λ`
(lines 1163–1164), `(2d - 1)((4d - 1)/3 + 1/2)` of `λ³` (lines 1171–1180), plus the two triples
`8(d - 1) β ε λ_GM` and `2 ε M λ_GM` that the source omits. For `d ≤ 1` the classes are
counted by meeting pairs, each carrying at most three triples of three bonds
(`KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le_of_le_two`); for `d ≥ 2` they have
`𝒩_links/(2d)` links each. -/
theorem norm_exp_sub_symmetricTrotter_le_hypercubicOpen_unrestricted
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.1.2 = e'.1.2 ∧ hypercubicOpenParity e.1.1 = hypercubicOpenParity e'.1.1) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        (NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
            ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2) *
          NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) • (𝕊).electric (𝕂).electric) *
            NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
              ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
              (List.ofFn fun i ↦ NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                (𝕂).gaugeMatter (fun _ ↦ parity ℂ) Prod.fst cls i)).prod *
          ((List.ofFn fun i ↦ NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
              (𝕂).gaugeMatter (fun _ ↦ parity ℂ) Prod.fst cls i)).reverse.prod *
            NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
              ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
              NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) • (𝕊).electric (𝕂).electric) *
                NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                  ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2))) ^ N‖ ≤
      |t| ^ 3 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / (6 * N ^ 2) *
        ((d - 1) * (32 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
              (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ^ 2 +
            8 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
              (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ +
            16 * (d - 1) *
              (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) ^ 2 *
              (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖)) +
          2 * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖m‖ * ‖lamGM‖ +
          2 * (4 * d - 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ ^ 2 +
          (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ^ 2 * ‖lamGM‖ +
          4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3) := by
  have h := KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested (K := 𝕂)
    (grp := Prod.fst) cls (fun v ↦ isJWString_parity c _) (fun v ↦ isCAR c _)
    (star_jwAnnihilation (isSelfAdjointString_hypercubicOpen c)
      (isAdjointMatter_hypercubicOpen c))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal_hypercubicOpen c))
    (hypercubicOpenBond c lamGM) (bondTerm_hypercubicOpenModel c elec helec lamE lamB lamGM m)
    (fun _ _ h ↦ eq_of_verts_hypercubicOpenBond_eq c lamGM h)
    (fun l l' l'' ↦ UnitaryBond.inter_nonempty_of_coloring hypercubicOpenParity
      (fun e ↦ hypercubicOpenParity_src_ne_dst e) l l' l'')
    (mass_hypercubicOpenModel c elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis_hypercubicOpen c))
    (isHermitian_magnetic_hypercubicOpen c elec helec lamE lamB lamGM m)
    (isHermitian_electric_hypercubicOpen c elec helec lamE lamB lamGM m hlamE hm helecH)
    (isHermitian_mass_hypercubicOpen c elec helec lamE lamB lamGM m hlamE hm helecH)
    (norm_electric_le_iSup_hypercubicOpen c elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup_hypercubicOpen c elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_hypercubicOpenStaggeredSign_le m) (fun _ ↦ le_rfl)
    t hN
  set β := ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖
  set ε := ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖
  have hβ : 0 ≤ β := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hε : 0 ≤ ε := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hle := KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le_of_or (𝕂) Prod.fst cls
    hβ hε (norm_nonneg m) (norm_nonneg lamGM) (Nat.cast_nonneg (Fintype.card Unit))
    (card_links_plaquette_hypercubicOpenModel c elec helec lamE lamB lamGM m)
    (card_filter_mem_links_plaquette_hypercubicOpenModel_le c elec helec lamE lamB lamGM m)
    (bondLinks_hypercubicOpenModel c elec helec lamE lamB lamGM m)
    (by convert isMatchingSplittingLE_hypercubicOpenModel c elec helec lamE lamB lamGM m hcls)
    (by
      rcases Nat.lt_or_ge d 2 with hd | hd
      · exact Or.inr (by omega)
      · exact Or.inl (two_mul_mul_card_filter_hypercubicOpenClass (Or.inl hd) hcls))
  rw [verts_hypercubicOpenBond_eq_bondVertices c elec helec lamE lamB lamGM m] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (sub_nonneg.mp ?_))
  have hP := card_plaquettes_hypercubicOpen_le (L := L) (d := d)
  set P := (Fintype.card (HypercubicOpenPlaquetteIndex L d) : ℝ)
  have hE := card_links_hypercubicOpen (L := L) (d := d)
  set E := (Fintype.card (HypercubicOpenLink L d) : ℝ)
  rw [← hE, Fintype.card_unit, Nat.cast_one]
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
  have hsub : 0 ≤ (64 * β * ε ^ 2 + 16 * β * ε * ‖lamGM‖) * (((d : ℝ) - 1) * E - P) +
      8 * β ^ 2 * ε * (4 * ((d : ℝ) - 1) ^ 2 * E - P * ((4 * (d - 1) : ℕ) : ℝ)) := by
    have := norm_nonneg lamGM
    refine add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg ?_ (by linarith))
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hε
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have key : |t| ^ 3 * E / (6 * N ^ 2) *
        ((d - 1) * (32 * β * ε ^ 2 + 8 * β * ε * ‖lamGM‖ + 16 * (d - 1) * β ^ 2 * ε) +
          2 * ε * ‖m‖ * ‖lamGM‖ + 2 * (4 * d - 1) * ε * ‖lamGM‖ ^ 2 + ε ^ 2 * ‖lamGM‖ +
          4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3) -
      |t| ^ 3 / (12 * N ^ 2) *
        (P * (64 * β * ε ^ 2 + 16 * β * ε * ‖lamGM‖ * 1 +
            8 * ((4 * (d - 1) : ℕ) : ℝ) * β ^ 2 * ε) +
          E * (4 * ε * ‖m‖ * ‖lamGM‖ * 1 + 4 * (2 * ((2 * d : ℕ) : ℝ) - 1) * ε * ‖lamGM‖ ^ 2 *
            1 ^ 2 + 2 * ε ^ 2 * ‖lamGM‖ * 1) +
          2 * E * (2 * ((2 * d : ℕ) : ℝ) * ‖m‖ * ‖lamGM‖ ^ 2 * 1 + ‖m‖ ^ 2 * ‖lamGM‖ * 1) +
          2 * E * ((((2 * d : ℕ) : ℝ) - 1) * ((2 * ((2 * d : ℕ) : ℝ) - 1) / 3 + 1 / 2)) *
            ‖lamGM‖ ^ 3 * 1) =
      |t| ^ 3 / (12 * N ^ 2) *
        ((64 * β * ε ^ 2 + 16 * β * ε * ‖lamGM‖) * (((d : ℝ) - 1) * E - P) +
          8 * β ^ 2 * ε * (4 * ((d : ℝ) - 1) ^ 2 * E - P * ((4 * (d - 1) : ℕ) : ℝ))) := by
    push_cast
    field_simp
    ring
  rw [key]
  exact mul_nonneg (by positivity) hsub

end FiniteGroupFermion

end LGT

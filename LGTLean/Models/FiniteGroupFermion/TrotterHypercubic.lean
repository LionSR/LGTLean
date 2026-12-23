/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Hypercubic
import LGTLean.Reduction.Digital.TrotterVanishing

/-!
# The Trotter bounds on the hypercubic torus in closed form

For the model of `LGTLean.Models.FiniteGroupFermion.Hypercubic` on the periodic hypercubic
lattice `(ℤ_L)^d`, `L` even and `L > 2`, with the `2d` gauge–matter parts of arXiv:1804.02082
(the links of one direction starting at even or at odd vertices, line 401 and `Trott`,
line 560, in any order), the counts of `LGTLean.Reduction.Digital.TrotterCubic` and
`LGTLean.Reduction.Digital.TrotterVanishing` evaluate in closed form with
`𝒩_links = d L^d`: there are `L^d` vertices and `(d - 1) 𝒩_links` plaquette terms (both
orientations), every plaquette has four links, every link lies in `4(d - 1)` plaquette terms,
and the `2d` classes of links are perfect matchings.

* First order (`LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubic`):
  `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²)`,
  `firstordertrott` (lines 567–573) with `d_U = 1` and the corrected gauge–matter constant
  `(2d - 1)/2` in place of the printed `(2d - 1)/4`.
* Second order (`LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubic`):
  `‖e^{-iHt} - 𝒰_{2,N}(t)‖ ≤ |t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM
  + 16 (d - 1) β² ε) + 2 ε M λ_GM + 2(4d - 1) ε λ_GM² + ε² λ_GM + 4d M λ_GM² + M² λ_GM
  + (2d - 1)((4d - 1)/3 + 1/2) λ_GM³)`. Every coefficient of `secondordertrott`
  (lines 579–586) with `d_U = 1` is reproduced; the terms `8(d - 1) β ε λ_GM` and
  `2 ε M λ_GM` are the triples `[[H_B, H_E], H_GM]` and `[[H_E, H_GM], H_M]`, which the source
  omits (lines 1157–1164) and which do not vanish.

Here `ε` and `β` are the largest norms of the electric and the magnetic terms
(`λ_E max_j |f(j)|` and `λ_B` in the source), and `M`, `λ_GM` the norms of the mass and of the
coupling. The source writes `𝒩_links = d (L - 1) L^{d-1}` (line 587), the number of links with
open boundary conditions; on the periodic lattice `𝒩_links = d L^d`. At `d = 2` the bounds are
those of `LGTLean.Models.FiniteGroupFermion.TrotterClosedForm` and
`LGTLean.Models.FiniteGroupFermion.TrotterClosedFormSharp`.

**Local fix (constants of the nested commutators):** the second-order bound contains the
triples `β ε λ` and `ε M λ` that the source omits, and the first-order constant of `λ_GM²` is
twice the printed one. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

**Scope restriction (finite groups, one-dimensional representation, even hypercubic torus with
`L > 2`):** the source states the bounds for `U(1)` and `SU(2)` on a cubic lattice; here the
group is finite, the representation a character (`d_U = 1`) and the lattice the periodic
hypercubic lattice of even side `L > 2`. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.hypercubicClass` — the `2d` gauge–matter parts of the source.

## Main results

* `LGT.FiniteGroupFermion.isMatchingSplitting_hypercubicModel` — the `2d` parts are perfect
  matchings.
* `LGT.FiniteGroupFermion.card_filter_mem_links_plaquette_hypercubicModel` — every link lies in
  `4(d - 1)` plaquette terms.
* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubic` — the first-order bound.
* `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubic` — the second-order bound.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L d : ℕ}

/-- **The hypercubic torus has `𝒩_links = d L^d` links**, against the `d (L - 1) L^{d-1}` of
open boundary conditions in arXiv:1804.02082, line 587. -/
theorem card_links_hypercubic [NeZero L] :
    (Fintype.card ((Fin d → ZMod L) × Fin d) : ℝ) = d * L ^ d := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

/-- The hypercubic torus has `L^d` vertices, `𝒩_links/d`. -/
theorem card_vertices_hypercubic [NeZero L] :
    (Fintype.card (Fin d → ZMod L) : ℝ) = L ^ d := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

/-- **There are `(d - 1) 𝒩_links` plaquette terms**, the `d(d - 1)/2` planes at every vertex in
both orientations, as in arXiv:1804.02082, `H_B` (line 155). -/
theorem card_plaquettes_hypercubic [NeZero L] :
    (Fintype.card (HypercubicPlaquetteIndex L d) : ℝ) = d * (d - 1) * L ^ d := by
  rw [Fintype.card_prod, card_ne_directions, Nat.cast_mul, Nat.cast_sub (Nat.le_mul_self d),
    card_vertices_hypercubic]
  push_cast
  ring

/-- The count `4(d - 1)` of plaquette terms through a link, times the number of plaquette terms,
in the reals. -/
theorem card_plaquettes_mul_four_mul_sub_one [NeZero L] :
    (Fintype.card (HypercubicPlaquetteIndex L d) : ℝ) * ((4 * (d - 1) : ℕ) : ℝ) =
      d * (d - 1) * L ^ d * (4 * (d - 1)) := by
  rw [card_plaquettes_hypercubic]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub hd]
    push_cast
    ring

/-- **The classes of the gauge–matter parts**: `d π + μ` for a link starting at a vertex of
parity `π` in the direction `μ`, the `2d` parts `H_{GM,i}` of arXiv:1804.02082 (the links of one
direction starting at even or at odd vertices, line 401 and `Trott`, line 560). -/
def hypercubicClass (hL : 2 ∣ L) (e : (Fin d → ZMod L) × Fin d) : Fin (2 * d) :=
  finProdFinEquiv (⟨(hypercubicParity hL e.1).val, ZMod.val_lt _⟩, e.2)

/-- Two links are in the same class of `hypercubicClass` exactly when they have the same
direction and start at vertices of the same parity. -/
theorem hypercubicClass_eq_iff (hL : 2 ∣ L) (e e' : (Fin d → ZMod L) × Fin d) :
    hypercubicClass hL e = hypercubicClass hL e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1 := by
  rw [hypercubicClass, hypercubicClass, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
    Fin.mk.injEq, (ZMod.val_injective 2).eq_iff, and_comm]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L] (hL : 2 ∣ L)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (Fin d → ZMod L)]

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => hypercubicModel (d := d) c hL elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => hypercubicSystem (d := d) c hL

omit [LinearOrder (Fin d → ZMod L)] in
/-- The links of a plaquette term of the model are those of its square. -/
theorem links_plaquette_hypercubicModel (p : HypercubicPlaquetteIndex L d) :
    ((𝕂).plaquette p).2.links = (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links :=
  rfl

omit [LinearOrder (Fin d → ZMod L)] in
/-- The link of the bond of a link is the link itself. -/
theorem bondLinks_hypercubicModel (l : (Fin d → ZMod L) × Fin d) :
    (𝕂).bondLinks Prod.fst l = {l} := by
  ext e
  simp [KogutSusskind.bondLinks, hypercubicModel, KogutSusskind.linkHopping, Lattice.Path.links]

/-- The end points of the bond of a link are the end points of the link. -/
theorem bondVertices_hypercubicModel (l : (Fin d → ZMod L) × Fin d) :
    (𝕂).bondVertices Prod.fst l =
      {(hypercubicTorus L d).src l, (hypercubicTorus L d).dst l} := by
  ext v
  simp [KogutSusskind.bondVertices, hypercubicModel, KogutSusskind.linkHopping]
  tauto

variable [Fact (1 < L)]

omit [LinearOrder (Fin d → ZMod L)] in
/-- **Every plaquette term of the model has four links**, for `L > 1`. -/
theorem card_links_plaquette_hypercubicModel (p : HypercubicPlaquetteIndex L d) :
    ((𝕂).plaquette p).2.links.card = 4 := by
  rw [links_plaquette_hypercubicModel]
  exact card_links_hypercubicPlaquette _ p.2.property

omit [LinearOrder (Fin d → ZMod L)] in
/-- **Every link of the model lies in `4(d - 1)` plaquette terms**, for `L > 1`: the
`4(d - 1)` plaquette terms through a link of arXiv:1804.02082, line 1160. -/
theorem card_filter_mem_links_plaquette_hypercubicModel (e : (Fin d → ZMod L) × Fin d) :
    (univ.filter fun p ↦ e ∈ ((𝕂).plaquette p).2.links).card = 4 * (d - 1) :=
  card_filter_mem_links_hypercubicPlaquette e

/-- The end points of the unitary bond of a link are the end points of its bond term. -/
theorem verts_hypercubicBond_eq_bondVertices :
    (fun l ↦ (hypercubicBond c hL lamGM l).verts) = (𝕂).bondVertices Prod.fst := by
  funext l
  ext v
  rw [bondVertices_hypercubicModel]
  simp [UnitaryBond.verts, linkBond]

/-- **The gauge–matter parts of the source are perfect matchings of the hypercubic torus**: for
`L > 2` even and classes `cls` with the link sets of the source (the links of one direction
starting at even or at odd vertices, arXiv:1804.02082, line 401), every vertex is an end point
of exactly one bond of each of the `2d` classes, different bonds have different end points, and
three pairwise meeting bonds share an end point. -/
theorem isMatchingSplitting_hypercubicModel (hL2 : 2 < L)
    {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1) :
    IsMatchingSplitting ((𝕂).bondVertices Prod.fst) cls where
  card_ends l := by
    rw [bondVertices_hypercubicModel]
    exact Finset.card_pair (hypercubic_src_ne_dst l)
  ends_injective l l' h := by
    rw [bondVertices_hypercubicModel, bondVertices_hypercubicModel] at h
    have h' := congrArg (fun s : Finset (Fin d → ZMod L) ↦ (s : Set (Fin d → ZMod L))) h
    simp only [Finset.coe_pair] at h'
    exact eq_of_hypercubic_pair_eq hL2 h'
  triangle l l' l'' h₁ h₂ h₃ := by
    rw [← verts_hypercubicBond_eq_bondVertices c hL elec helec lamE lamB lamGM m] at *
    convert UnitaryBond.inter_nonempty_of_coloring (bond := hypercubicBond c hL lamGM)
      (hypercubicParity hL) (fun e ↦ hypercubicParity_src_ne_dst hL e) l l' l'' h₁ h₂ h₃
  star := by
    have hends : ∀ v, (univ.filter fun l ↦ v ∈ (𝕂).bondVertices Prod.fst l) =
        univ.filter fun l ↦ (hypercubicTorus L d).src l = v ∨ (hypercubicTorus L d).dst l = v :=
      fun v ↦ by
        ext l
        simp only [mem_filter, mem_univ, true_and, bondVertices_hypercubicModel, mem_insert,
          mem_singleton]
        tauto
    refine IsMatchingSplitting.star_of_card (fun v ↦ ?_) (fun v k ↦ ?_)
    · rw [hends, card_filter_hypercubic_ends]
    · set S := univ.filter fun l ↦ (hypercubicTorus L d).src l = v ∨
        (hypercubicTorus L d).dst l = v
      have hinj : Set.InjOn cls S := fun l hl l' hl' h ↦ by
        obtain ⟨hdir, hpar⟩ := (hcls l l').mp h
        exact eq_of_hypercubicParity_eq hL (mem_filter.mp hl).2 (mem_filter.mp hl').2 hdir hpar
      have himage : S.image cls = univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_image_of_injOn hinj, card_filter_hypercubic_ends, Fintype.card_fin])
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (himage ▸ Finset.mem_univ k)
      refine ⟨l, ?_, rfl⟩
      have := (Finset.ext_iff.mp (hends v) l).mpr hl
      simpa using this

variable (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hlamE hm helecH in
/-- **The first-order Trotter error on the hypercubic torus in closed form**: on the periodic
hypercubic lattice `(ℤ_L)^d` with `L > 2` even and the `2d` gauge–matter parts of the source
(in any order), `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε + M λ_GM
+ (2d - 1)/2 λ_GM²)` with `𝒩_links = d L^d`, `ε` and `β` the largest norms of the electric and
magnetic terms. This is `firstordertrott` of arXiv:1804.02082 (lines 567–573) for `d_U = 1`,
with the gauge–matter constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`. -/
theorem norm_exp_sub_trotter_le_hypercubic (hL2 : 2 < L)
    {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        (NormedSpace.exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2) *
          NormedSpace.exp ((-Complex.I * (t / N : ℝ)) • (𝕊).electric (𝕂).electric) *
          NormedSpace.exp ((-Complex.I * (t / N : ℝ)) • ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
          (List.ofFn fun i ↦ NormedSpace.exp ((-Complex.I * (t / N : ℝ)) •
            (𝕂).gaugeMatter (fun _ ↦ parity ℂ) Prod.fst cls i)).prod) ^ N‖ ≤
      t ^ 2 * (d * L ^ d) / N *
        (4 * (d - 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) *
            (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) +
          ‖lamGM‖ * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) + ‖m‖ * ‖lamGM‖ +
          (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  have h := KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond (K := 𝕂)
    (grp := Prod.fst) cls (fun v ↦ isJWString_parity c _) (fun v ↦ isCAR c _)
    (star_jwAnnihilation (isSelfAdjointString_hypercubic c hL) (isAdjointMatter_hypercubic c hL))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal_hypercubic c hL))
    (hypercubicBond c hL lamGM) (bondTerm_hypercubicModel c hL elec helec lamE lamB lamGM m)
    (fun _ _ h ↦ eq_of_verts_hypercubicBond_eq c hL lamGM hL2 h)
    (mass_hypercubicModel c hL elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis_hypercubic c hL))
    (isHermitian_magnetic_hypercubic c hL elec helec lamE lamB lamGM m)
    (isHermitian_electric_hypercubic c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (isHermitian_mass_hypercubic c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (norm_electric_le_iSup_hypercubic c hL elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup_hypercubic c hL elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_hypercubicStaggeredSign_le hL m) (fun _ ↦ le_rfl) t hN
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_unit, Nat.cast_one,
    KogutSusskind.sum_card_filter_mem_links (𝕂)
      (card_links_plaquette_hypercubicModel c hL elec helec lamE lamB lamGM m),
    KogutSusskind.sum_card_bondLinks (𝕂) Prod.fst
      (bondLinks_hypercubicModel c hL elec helec lamE lamB lamGM m),
    KogutSusskind.sum_card_meet_lt (𝕂) Prod.fst cls
      (bondLinks_hypercubicModel c hL elec helec lamE lamB lamGM m)
      (by convert isMatchingSplitting_hypercubicModel c hL elec helec lamE lamB lamGM m hL2 hcls),
    card_links_hypercubic, card_vertices_hypercubic, card_plaquettes_hypercubic]
  push_cast
  field_simp

include hlamE hm helecH in
/-- **The second-order Trotter error on the hypercubic torus with the constants of the source**:
on the periodic hypercubic lattice `(ℤ_L)^d` with `L > 2` even and the `2d` gauge–matter parts of
the source (in any order), `N` steps of the symmetric product formula differ from `e^{-iHt}` by
at most `|t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM + 16 (d - 1) β² ε) + 2 ε M λ_GM
+ 2(4d - 1) ε λ_GM² + ε² λ_GM + 4d M λ_GM² + M² λ_GM + (2d - 1)((4d - 1)/3 + 1/2) λ_GM³)` with
`𝒩_links = d L^d`. This is `secondordertrott` of arXiv:1804.02082 (lines 579–586) for `d_U = 1`,
with all its coefficients: `32(d - 1)` of `β ε²` and `16(d - 1)²` of `β² ε` (lines 1159–1160),
`2(2(2d - 1) + 1)` of `ε λ²` and `1` of `ε² λ` (lines 1161–1162), `4d` of `M λ²` and `1` of `M² λ`
(lines 1163–1164), `(2d - 1)((4d - 1)/3 + 1/2)` of `λ³` (lines 1171–1180), plus the two triples
`8(d - 1) β ε λ_GM` and `2 ε M λ_GM` that the source omits. -/
theorem norm_exp_sub_symmetricTrotter_le_hypercubic (hL2 : 2 < L)
    {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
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
      |t| ^ 3 * (d * L ^ d) / (6 * N ^ 2) *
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
    (star_jwAnnihilation (isSelfAdjointString_hypercubic c hL) (isAdjointMatter_hypercubic c hL))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal_hypercubic c hL))
    (hypercubicBond c hL lamGM) (bondTerm_hypercubicModel c hL elec helec lamE lamB lamGM m)
    (fun _ _ h ↦ eq_of_verts_hypercubicBond_eq c hL lamGM hL2 h)
    (fun l l' l'' ↦ UnitaryBond.inter_nonempty_of_coloring (hypercubicParity hL)
      (fun e ↦ hypercubicParity_src_ne_dst hL e) l l' l'')
    (mass_hypercubicModel c hL elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis_hypercubic c hL))
    (isHermitian_magnetic_hypercubic c hL elec helec lamE lamB lamGM m)
    (isHermitian_electric_hypercubic c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (isHermitian_mass_hypercubic c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (norm_electric_le_iSup_hypercubic c hL elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup_hypercubic c hL elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_hypercubicStaggeredSign_le hL m) (fun _ ↦ le_rfl) t hN
  refine h.trans_eq ?_
  rw [verts_hypercubicBond_eq_bondVertices c hL elec helec lamE lamB lamGM m,
    KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_eq (𝕂) Prod.fst cls _ _ _ _ _
      (card_links_plaquette_hypercubicModel c hL elec helec lamE lamB lamGM m)
      (card_filter_mem_links_plaquette_hypercubicModel c hL elec helec lamE lamB lamGM m)
      (bondLinks_hypercubicModel c hL elec helec lamE lamB lamGM m)
      (by convert isMatchingSplitting_hypercubicModel c hL elec helec lamE lamB lamGM m hL2 hcls),
    Fintype.card_unit, Nat.cast_one, card_links_hypercubic, card_vertices_hypercubic]
  have h₁ := card_plaquettes_hypercubic (L := L) (d := d)
  have h₂ := card_plaquettes_mul_four_mul_sub_one (L := L) (d := d)
  push_cast at h₁ h₂ ⊢
  set β := ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖
  set ε := ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖
  linear_combination |t| ^ 3 / (12 * N ^ 2) *
    ((64 * β * ε ^ 2 + 16 * β * ε * ‖lamGM‖) * h₁ + 8 * β ^ 2 * ε * h₂)

end FiniteGroupFermion

end LGT

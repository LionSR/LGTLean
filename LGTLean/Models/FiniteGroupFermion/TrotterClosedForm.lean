/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.TrotterSharp
import LGTLean.Reduction.Digital.TrotterCubic

/-!
# The Trotter bounds of a finite gauge group with staggered fermions in closed form

The first- and second-order Trotter bounds
`LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_unitaryBond` and
`LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_sharpNested` are stated with counts
of meeting local terms. On the `L × L` torus, `L` even and `L > 2`, with the four gauge–matter
parts of arXiv:1804.02082 (the horizontal and vertical links starting at even and at odd
vertices, lines 395–401 and `Trott`, line 560), the counts of
`LGTLean.Reduction.Digital.TrotterCubic` evaluate to closed forms with `𝒩_links = 2L²`:
every plaquette has four links and meets ten plaquette terms (itself, its reverse and the four
neighbours in both orientations), and the four classes of links are perfect matchings.

* First order: `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4 ε β + λ_GM ε + M λ_GM + (3/2) λ_GM²)`.
  This is `firstordertrott` (lines 567–573) at `d = 2`, `d_U = 1`, with the corrected
  gauge–matter constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`.
* Second order: `‖e^{-iHt} - 𝒰_{2,N}(t)‖ ≤ |t|³ 𝒩_links/(6N²) (32 β ε² + 40 β² ε + 8 β ε λ_GM
  + 14 ε λ_GM² + ε² λ_GM + 2 ε M λ_GM + 8 M λ_GM² + M² λ_GM + (21/2) λ_GM³)`. Against
  `secondordertrott` (lines 579–586) at `d = 2`, `d_U = 1`, whose bracket is
  `32 β ε² + 16 β² ε + 14 ε λ² + ε² λ + 8 M λ² + M² λ + (17/2) λ³`, five coefficients agree; the
  coefficients `40` of `β² ε` and `21/2` of `λ³` are larger since the counts include triples
  whose nested commutators vanish (by the Jacobi identity, and since `[h_l, h_{l'}]` does not act
  at the common vertex); the terms `β ε λ` and `ε M λ` are triples the source omits.

Here `ε` and `β` are the largest norms of the electric and the magnetic terms
(`λ_E max_j |f(j)|` and `λ_B` in the source), and `M`, `λ_GM` the norms of the mass and of the
coupling.

**Local fix (constants of the nested commutators):** the second-order constants of `β² ε` and
`λ³` exceed those of the source, and the bound contains the triples `β ε λ` and `ε M λ` that the
source omits; the first-order constant of `λ_GM²` is twice the printed one. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

**Scope restriction (finite groups, one-dimensional representation, even torus with `L > 2`):**
the source states the bounds for `U(1)` and `SU(2)` on a cubic lattice of any dimension; here
the group is finite, the representation a character (`d_U = 1`) and the lattice the `L × L`
torus with `L` even and `L > 2`. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `LGT.FiniteGroupFermion.gaugeMatterClass` — the four gauge–matter parts of the source.
* `LGT.FiniteGroupFermion.isMatchingSplitting_model` — the parts are perfect matchings.
* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_closedForm` — the first-order bound.
* `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_closedForm` — the second-order bound.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L : ℕ}

/-- `1 ≠ 0` and `2 ≠ 0` in `ZMod L` for `L > 2`. -/
theorem one_ne_zero_two_ne_zero (hL2 : 2 < L) : (1 : ZMod L) ≠ 0 ∧ (2 : ZMod L) ≠ 0 := by
  constructor
  · intro h0
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 L).mp (by exact_mod_cast h0))
    omega
  · intro h0
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).mp (by exact_mod_cast h0))
    omega

/-- The plaquettes sharing a link with the plaquette at `v` are those at `v` and at its four
neighbours. -/
theorem not_disjoint_plaquetteLinks_iff (v w : ZMod L × ZMod L) :
    ¬Disjoint (plaquetteLinks v) (plaquetteLinks w) ↔
      w ∈ ({v, (v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)} :
        Finset (ZMod L × ZMod L)) := by
  conv_lhs => rw [plaquetteLinks]
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, not_and_or, not_not,
    mem_plaquetteLinks_false, mem_plaquetteLinks_true, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := w
  simp only [Prod.mk.injEq, add_sub_cancel_right]
  tauto

/-- **The plaquette has four links** for `L > 1`. -/
theorem card_plaquetteLinks [Fact (1 < L)] (v : ZMod L × ZMod L) :
    (plaquetteLinks v).card = 4 := by
  obtain ⟨a, b⟩ := v
  simp [plaquetteLinks, Prod.ext_iff]

/-- **A plaquette shares links with five plaquettes**, itself and its four neighbours, for
`L > 2`. -/
theorem card_filter_not_disjoint_plaquetteLinks [NeZero L] (hL2 : 2 < L)
    (v : ZMod L × ZMod L) :
    (univ.filter fun w ↦ ¬Disjoint (plaquetteLinks v) (plaquetteLinks w)).card = 5 := by
  obtain ⟨h1, h2⟩ := one_ne_zero_two_ne_zero hL2
  simp only [not_disjoint_plaquetteLinks_iff, Finset.filter_mem_eq_inter, Finset.univ_inter]
  obtain ⟨a, b⟩ := v
  have p1 : ∀ x : ZMod L, x ≠ x + 1 := fun x h ↦ h1 (by linear_combination -h)
  have p2 : ∀ x : ZMod L, x ≠ x - 1 := fun x h ↦ h1 (by linear_combination h)
  have p3 : ∀ x : ZMod L, x + 1 ≠ x - 1 := fun x h ↦ h2 (by linear_combination h)
  have p4 : ∀ x : ZMod L, x + 1 ≠ x := fun x h ↦ p1 x h.symm
  have p5 : ∀ x : ZMod L, x - 1 ≠ x := fun x h ↦ p2 x h.symm
  have p6 : ∀ x : ZMod L, x - 1 ≠ x + 1 := fun x h ↦ p3 x h.symm
  repeat rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff, p1, p2, p3, p4, p5])]
  rfl

/-- The link set of `linkPart` from the parity of the starting vertex and the direction. -/
theorem linkPart_eq_linkPart_iff (hL : 2 ∣ L) (e e' : (ZMod L × ZMod L) × Bool) :
    linkPart hL e = linkPart hL e' ↔
      plaquetteParity hL e.1 = plaquetteParity hL e'.1 ∧ e.2 = e'.2 := by
  obtain ⟨x, b⟩ := e
  obtain ⟨x', b'⟩ := e'
  have key : ∀ (p p' : ZMod 2) (b b' : Bool),
      ((if p = 0 then (if b then DigitalPart.evenVertical else DigitalPart.evenHorizontal)
        else (if b then DigitalPart.oddVertical else DigitalPart.oddHorizontal)) =
      (if p' = 0 then (if b' then DigitalPart.evenVertical else DigitalPart.evenHorizontal)
        else (if b' then DigitalPart.oddVertical else DigitalPart.oddHorizontal))) ↔
        p = p' ∧ b = b' := by decide
  exact key _ _ _ _

/-- **The four links at a vertex lie in the four different link sets** of `linkPart`: the links
to the right and up start at the vertex, the links to the left and down at vertices of the other
parity. -/
theorem linkPart_injOn (hL : 2 ∣ L) [Fact (1 < L)] (v : ZMod L × ZMod L) :
    Set.InjOn (linkPart hL) {l | l ∈ [torusRight v, torusUp v, torusLeft v, torusDown v]} := by
  have hp : ∀ x : ZMod 2, x ≠ x + 1 := by decide
  intro l hl l' hl' h
  rw [linkPart_eq_linkPart_iff] at h
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hl hl'
  obtain ⟨a, b⟩ := v
  rcases hl with rfl | rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl | rfl <;>
    simp_all [torusLeft, torusDown, plaquetteParity_mk_sub_one, plaquetteParity_mk_mk_sub_one]

/-- **The classes of the gauge–matter parts**: `2 π + δ` for a link starting at a vertex of
parity `π` in the direction `δ` (`0` horizontal, `1` vertical), the order
`H_{GM,1e}, H_{GM,2e}, H_{GM,1o}, H_{GM,2o}` of arXiv:1804.02082, lines 395–401 and 517. -/
def gaugeMatterClass (hL : 2 ∣ L) (e : (ZMod L × ZMod L) × Bool) : Fin 4 :=
  finProdFinEquiv (m := 2) (n := 2)
    (⟨(plaquetteParity hL e.1).val, ZMod.val_lt _⟩, if e.2 then 1 else 0)

/-- The classes of `gaugeMatterClass` are the link sets of `linkPart`. -/
theorem gaugeMatterClass_eq_iff (hL : 2 ∣ L) (e e' : (ZMod L × ZMod L) × Bool) :
    gaugeMatterClass hL e = gaugeMatterClass hL e' ↔ linkPart hL e = linkPart hL e' := by
  rw [linkPart_eq_linkPart_iff, gaugeMatterClass, gaugeMatterClass,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.mk.injEq, (ZMod.val_injective 2).eq_iff]
  obtain ⟨_, _ | _⟩ := e <;> obtain ⟨_, _ | _⟩ := e' <;> simp

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L] (hL : 2 ∣ L)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (ZMod L × ZMod L)]

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => model c hL elec helec lamE lamB lamGM m

omit [LinearOrder (ZMod L × ZMod L)] in
/-- The plaquette terms of the model are the plaquettes in both orientations. -/
theorem links_plaquette_model (p : (ZMod L × ZMod L) × Bool) :
    ((𝕂).plaquette p).2.links = plaquetteLinks p.1 := by
  change (orientedPlaquette p).2.links = _
  obtain ⟨⟨a, b⟩, _ | _⟩ := p <;>
    ext e <;> simp [orientedPlaquette, squarePlaquette, Lattice.Path.reverse,
      Lattice.Path.append, Lattice.Path.links, plaquetteLinks]
  tauto

omit [LinearOrder (ZMod L × ZMod L)] in
/-- The link of the bond of a link is the link itself. -/
theorem bondLinks_model (l : (ZMod L × ZMod L) × Bool) :
    (𝕂).bondLinks Prod.fst l = {l} := by
  ext e
  simp [KogutSusskind.bondLinks, model, KogutSusskind.linkHopping, Lattice.Path.links]

/-- The end points of the bond of a link are the end points of the link. -/
theorem bondVertices_model (l : (ZMod L × ZMod L) × Bool) :
    (𝕂).bondVertices Prod.fst l = {(squareTorus L).src l, (squareTorus L).dst l} := by
  ext v
  simp [KogutSusskind.bondVertices, model, KogutSusskind.linkHopping]
  tauto

omit [LinearOrder (ZMod L × ZMod L)] in
/-- Every plaquette term of the model has four links. -/
theorem card_links_plaquette_model [Fact (1 < L)] (p : (ZMod L × ZMod L) × Bool) :
    ((𝕂).plaquette p).2.links.card = 4 := by
  rw [links_plaquette_model]
  exact card_plaquetteLinks _

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **Every plaquette term of the model shares links with ten plaquette terms**, the two
orientations of itself and of its four neighbours, for `L > 2`. -/
theorem card_meet_plaquette_model (hL2 : 2 < L) (p : (ZMod L × ZMod L) × Bool) :
    (univ.filter fun p' ↦
      ¬Disjoint ((𝕂).plaquette p).2.links ((𝕂).plaquette p').2.links).card = 10 := by
  simp only [links_plaquette_model]
  have e : (univ.filter fun p' : (ZMod L × ZMod L) × Bool ↦
      ¬Disjoint (plaquetteLinks p.1) (plaquetteLinks p'.1)) =
      (univ.filter fun w ↦ ¬Disjoint (plaquetteLinks p.1) (plaquetteLinks w)) ×ˢ univ := by
    ext
    simp
  rw [e, Finset.card_product, card_filter_not_disjoint_plaquetteLinks hL2]
  rfl

variable [Fact (1 < L)]

omit [Fact (1 < L)] in
/-- The links at a vertex of the torus, as bonds of the model. -/
theorem filter_mem_bondVertices_model (v : ZMod L × ZMod L) :
    (univ.filter fun l ↦ v ∈ (𝕂).bondVertices Prod.fst l) =
      [torusRight v, torusUp v, torusLeft v, torusDown v].toFinset := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, bondVertices_model,
    Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, torusLinks_iff]
  tauto

/-- **The gauge–matter parts of the source are perfect matchings of the even torus**: for
`L > 2` even and classes `cls` with the link sets of `linkPart` (the links of one direction
starting at even or at odd vertices, arXiv:1804.02082, line 401), every vertex is an end point of
exactly one bond of each class, different bonds have different end points, and three pairwise
meeting bonds share an end point. -/
theorem isMatchingSplitting_model (hL2 : 2 < L) {cls : (ZMod L × ZMod L) × Bool → Fin 4}
    (hcls : ∀ e e', cls e = cls e' ↔ linkPart hL e = linkPart hL e') :
    IsMatchingSplitting ((𝕂).bondVertices Prod.fst) cls where
  card_ends l := by
    rw [bondVertices_model]
    exact Finset.card_pair (torus_src_ne_dst l)
  ends_injective l l' h := by
    rw [bondVertices_model, bondVertices_model] at h
    have h' := congrArg (fun s : Finset (ZMod L × ZMod L) ↦ (s : Set (ZMod L × ZMod L))) h
    simp only [Finset.coe_pair] at h'
    exact eq_of_torus_pair_eq hL2 h'
  triangle l l' l'' h₁ h₂ h₃ := by
    have hv : ∀ l, (𝕂).bondVertices Prod.fst l = (torusBond c hL lamGM l).verts := fun l ↦ by
      ext v
      rw [bondVertices_model]
      simp [UnitaryBond.verts, linkBond]
    simp only [hv] at *
    convert UnitaryBond.inter_nonempty_of_coloring (bond := torusBond c hL lamGM)
      (plaquetteParity hL) (fun e ↦ plaquetteParity_src_ne_dst hL e) l l' l'' h₁ h₂ h₃
  star := by
    refine IsMatchingSplitting.star_of_card (fun v ↦ ?_) (fun v k ↦ ?_)
    · rw [filter_mem_bondVertices_model, List.toFinset_card_of_nodup (nodup_torusLinks v)]
      rfl
    · set S := [torusRight v, torusUp v, torusLeft v, torusDown v].toFinset
      have hinj : Set.InjOn cls S := fun l hl l' hl' h ↦
        linkPart_injOn hL v (by simpa [S] using hl) (by simpa [S] using hl') ((hcls l l').mp h)
      have himage : S.image cls = univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup (nodup_torusLinks v)]
        rfl)
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (himage ▸ Finset.mem_univ k)
      refine ⟨l, ?_, rfl⟩
      have := (Finset.ext_iff.mp (filter_mem_bondVertices_model c hL elec helec lamE lamB lamGM
        m v) l).mpr hl
      simpa using this

/-- The gauge system of the model. -/
local notation "𝕊" => torusSystem c hL

omit [Fact (1 < L)] [LinearOrder (ZMod L × ZMod L)] in
/-- The torus has `2 L²` links. -/
theorem card_links_torus : (Fintype.card ((ZMod L × ZMod L) × Bool) : ℝ) = 2 * L ^ 2 := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
  push_cast
  ring

omit [Fact (1 < L)] [LinearOrder (ZMod L × ZMod L)] in
/-- The torus has `L²` vertices. -/
theorem card_vertices_torus : (Fintype.card (ZMod L × ZMod L) : ℝ) = L ^ 2 := by
  simp only [Fintype.card_prod, ZMod.card]
  push_cast
  ring

variable (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hlamE hm helecH in
/-- **The first-order Trotter error of the model in closed form**: on the even `L × L` torus
with `L > 2` and the four gauge–matter parts of the source (in any order),
`‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4 ε β + λ_GM ε + M λ_GM + (3/2) λ_GM²)` with
`𝒩_links = 2L²`, `ε` and `β` the largest norms of the electric and magnetic terms. This is
`firstordertrott` of arXiv:1804.02082 (lines 567–573) for `d = 2` and `d_U = 1`, with the
gauge–matter constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`. -/
theorem norm_exp_sub_trotter_le_closedForm (hL2 : 2 < L)
    {cls : (ZMod L × ZMod L) × Bool → Fin 4}
    (hcls : ∀ e e', cls e = cls e' ↔ linkPart hL e = linkPart hL e') (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        (NormedSpace.exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2) *
          NormedSpace.exp ((-Complex.I * (t / N : ℝ)) • (𝕊).electric (𝕂).electric) *
          NormedSpace.exp ((-Complex.I * (t / N : ℝ)) • ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
          (List.ofFn fun i ↦ NormedSpace.exp ((-Complex.I * (t / N : ℝ)) •
            (𝕂).gaugeMatter (fun _ ↦ parity ℂ) Prod.fst cls i)).prod) ^ N‖ ≤
      t ^ 2 * (2 * L ^ 2) / N *
        (4 * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) *
            (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) +
          ‖lamGM‖ * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) + ‖m‖ * ‖lamGM‖ +
          3 / 2 * ‖lamGM‖ ^ 2) := by
  have hmeet : ∑ i, ∑ j with i < j, ∑ l with cls l = i,
      ((univ.filter fun l' ↦ cls l' = j ∧
        (¬Disjoint ((𝕂).bondVertices Prod.fst l) ((𝕂).bondVertices Prod.fst l') ∨
          ¬Disjoint ((𝕂).bondLinks Prod.fst l) ((𝕂).bondLinks Prod.fst l'))).card : ℝ) =
      Fintype.card (ZMod L × ZMod L) * (4 * (4 - 1) / 2) := by
    convert KogutSusskind.sum_card_meet_lt (𝕂) Prod.fst cls
      (bondLinks_model c hL elec helec lamE lamB lamGM m)
      (by convert isMatchingSplitting_model c hL elec helec lamE lamB lamGM m hL2 hcls)
  refine (norm_exp_sub_trotter_le_unitaryBond c hL elec helec lamE lamB lamGM m hlamE hm helecH
    hL2 cls t hN).trans (le_of_eq ?_)
  rw [KogutSusskind.sum_card_filter_mem_links (𝕂) (card_links_plaquette_model c hL elec helec
      lamE lamB lamGM m),
    KogutSusskind.sum_card_bondLinks (𝕂) Prod.fst (bondLinks_model c hL elec helec lamE lamB
      lamGM m),
    hmeet, card_links_torus, card_vertices_torus]
  ring

include hlamE hm helecH in
/-- **The second-order Trotter error of the model in closed form**: on the even `L × L` torus
with `L > 2` and the four gauge–matter parts of the source (in any order), `N` steps of the
symmetric product formula differ from `e^{-iHt}` by at most
`|t|³ 𝒩_links/(6N²) (32 β ε² + 40 β² ε + 8 β ε λ_GM + 14 ε λ_GM² + ε² λ_GM + 2 ε M λ_GM
+ 8 M λ_GM² + M² λ_GM + (21/2) λ_GM³)` with `𝒩_links = 2L²`. Against `secondordertrott` of
arXiv:1804.02082 (lines 579–586) for `d = 2`, `d_U = 1`, the coefficients of `β ε²`, `ε λ²`,
`ε² λ`, `M λ²` and `M² λ` agree; `40 β² ε` (source `16`) and `(21/2) λ³` (source `17/2`) count
the triples whose commutators vanish by the Jacobi identity and by the support of `[h_l, h_l']`;
`8 β ε λ` and `2 ε M λ` are the triples the source omits (lines 1157–1164). -/
theorem norm_exp_sub_symmetricTrotter_le_closedForm (hL2 : 2 < L)
    {cls : (ZMod L × ZMod L) × Bool → Fin 4}
    (hcls : ∀ e e', cls e = cls e' ↔ linkPart hL e = linkPart hL e') (t : ℝ) {N : ℕ}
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
      |t| ^ 3 * (2 * L ^ 2) / (6 * N ^ 2) *
        (32 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
            (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ^ 2 +
          40 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) ^ 2 *
            (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) +
          8 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
            (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ +
          14 * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ ^ 2 +
          (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ^ 2 * ‖lamGM‖ +
          2 * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖m‖ * ‖lamGM‖ +
          8 * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ + 21 / 2 * ‖lamGM‖ ^ 3) := by
  refine (norm_exp_sub_symmetricTrotter_le_sharpNested c hL elec helec lamE lamB lamGM m hlamE hm
    helecH hL2 cls t hN).trans_eq ?_
  rw [KogutSusskind.nestedCommutatorSum_sharpNestedWeight_eq (𝕂) Prod.fst cls _ _ _ _ _
    (card_links_plaquette_model c hL elec helec lamE lamB lamGM m)
    (card_meet_plaquette_model c hL elec helec lamE lamB lamGM m hL2)
    (bondLinks_model c hL elec helec lamE lamB lamGM m)
    (by convert isMatchingSplitting_model c hL elec helec lamE lamB lamGM m hL2 hcls),
    card_links_torus, card_vertices_torus]
  ring

end FiniteGroupFermion

end LGT

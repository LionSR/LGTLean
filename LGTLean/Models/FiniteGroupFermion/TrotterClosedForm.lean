/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.Lattices.SquareTorusLinks
import LGTLean.Models.FiniteGroupFermion.Digital
import LGTLean.Models.FiniteGroupFermion.LatticeTrotter

/-!
# The Trotter bounds of a finite gauge group with staggered fermions in closed form

On the `L × L` torus, `L` even and `L > 2`, with the four gauge–matter parts of arXiv:1804.02082
(the horizontal and vertical links starting at even and at odd vertices, lines 395–401 and
`Trott`, line 560, in any order), the bounds of
`LGTLean.Models.FiniteGroupFermion.LatticeTrotter` hold with `𝒩_links = 2L²`: every plaquette
has four links, every link lies in four plaquette terms, the two plaquettes through it in both
orientations, and the four classes of links are perfect matchings.

* First order: `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4 ε β + λ_GM ε + M λ_GM + (3/2) λ_GM²)`.
  This is `firstordertrott` (lines 567–573) at `d = 2`, `d_U = 1`, with the corrected
  gauge–matter constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`.
* Second order: `‖e^{-iHt} - 𝒰_{2,N}(t)‖ ≤ |t|³ 𝒩_links/(6N²) (32 β ε² + 16 β² ε + 8 β ε λ_GM
  + 14 ε λ_GM² + ε² λ_GM + 2 ε M λ_GM + 8 M λ_GM² + M² λ_GM + (17/2) λ_GM³)`. Every coefficient of
  `secondordertrott` (lines 579–586) at `d = 2`, `d_U = 1` is reproduced; the terms `β ε λ_GM` and
  `ε M λ_GM` are the triples `[[H_B, H_E], H_GM]` and `[[H_E, H_GM], H_M]`, which the source omits
  and which do not vanish.

Here `ε` and `β` are the largest norms of the electric and the magnetic terms
(`λ_E max_j |f(j)|` and `λ_B` in the source), and `M`, `λ_GM` the norms of the mass and of the
coupling. For `L = 2` two links join neighbouring vertices, and the bounds do not apply.

**Local fix (constants of the nested commutators):** the second-order bound contains the triples
`β ε λ` and `ε M λ` that the source omits; the first-order constant of `λ_GM²` is twice the
printed one. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

**Scope restriction (finite groups, one-dimensional representation, even torus with `L > 2`):**
the source states the bounds for `U(1)` and `SU(2)` on a cubic lattice of any dimension; here
the group is finite, the representation a character (`d_U = 1`) and the lattice the `L × L`
torus with `L` even and `L > 2`. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `LGT.FiniteGroupFermion.gaugeMatterClass` — the four gauge–matter parts of the source.
* `LGT.FiniteGroupFermion.card_filter_mem_links_orientedPlaquette` — every link lies in four
  plaquette terms.
* `LGT.FiniteGroupFermion.isMatchingSplitting_model` — the parts are perfect matchings.
* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_closedForm` — the first-order bound.
* `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_closedForm` — the second-order bound,
  with the constants of the source.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L : ℕ}

/-! ### The links, plaquettes and link classes of the torus -/

/-- **A link of the torus is determined by its end points** when `L > 2`: for `L = 2` the links
from `(0, 0)` to `(1, 0)` and from `(1, 0)` to `(0, 0)` join the same vertices. -/
theorem eq_of_torus_pair_eq (hL2 : 2 < L) {e e' : (ZMod L × ZMod L) × Bool}
    (h : ({(squareTorus L).src e, (squareTorus L).dst e} : Set (ZMod L × ZMod L)) =
      {(squareTorus L).src e', (squareTorus L).dst e'}) : e = e' := by
  obtain ⟨h1, h2⟩ := one_ne_zero_two_ne_zero_of_two_lt hL2
  rw [Set.pair_eq_pair_iff] at h
  obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> obtain ⟨⟨a', b'⟩, _ | _⟩ := e' <;>
    simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨⟨p1, p2⟩, p3, p4⟩ | ⟨⟨p1, p2⟩, p3, p4⟩ <;> subst p1 p2 <;>
    first
      | rfl
      | exact absurd (by linear_combination p3 : (1 : ZMod L) = 0) h1
      | exact absurd (by linear_combination p4 : (1 : ZMod L) = 0) h1
      | exact absurd (by linear_combination p3 : (2 : ZMod L) = 0) h2
      | exact absurd (by linear_combination p4 : (2 : ZMod L) = 0) h2

/-- Every link of the even torus joins vertices of different parity. -/
theorem plaquetteParity_src_ne_dst (hL : 2 ∣ L) (e : (ZMod L × ZMod L) × Bool) :
    plaquetteParity hL ((squareTorus L).src e) ≠ plaquetteParity hL ((squareTorus L).dst e) := by
  rw [plaquetteParity_dst]
  exact (by decide : ∀ x : ZMod 2, x ≠ x + 1) _

/-- The plaquette terms of the model are the plaquettes in both orientations. -/
theorem links_orientedPlaquette (p : (ZMod L × ZMod L) × Bool) :
    (orientedPlaquette p).2.links = plaquetteLinks p.1 := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := p <;>
    ext e <;> simp [orientedPlaquette, squarePlaquette, Lattice.Path.reverse,
      Lattice.Path.append, Lattice.Path.links, plaquetteLinks]
  tauto

/-- **Every plaquette term has four links** for `L > 1`. -/
theorem card_links_orientedPlaquette [Fact (1 < L)] (p : (ZMod L × ZMod L) × Bool) :
    (orientedPlaquette p).2.links.card = 4 := by
  rw [links_orientedPlaquette]
  obtain ⟨⟨a, b⟩, _⟩ := p
  simp [plaquetteLinks, Prod.ext_iff]

/-- **Every link lies in four plaquette terms**, for `L > 1`: the plaquettes at `w` and at
`w - 2̂` for a horizontal link `(w, 1)`, at `w` and at `w - 1̂` for a vertical one, in both
orientations. The `4(d - 1)` plaquette terms through a link of arXiv:1804.02082, lines 1150 and
1160, at `d = 2`. -/
theorem card_filter_mem_links_orientedPlaquette [NeZero L] [Fact (1 < L)]
    (e : (ZMod L × ZMod L) × Bool) :
    (univ.filter fun p ↦ e ∈ (orientedPlaquette p).2.links).card = 4 := by
  simp only [links_orientedPlaquette]
  obtain ⟨⟨a, b⟩, _ | _⟩ := e
  · have e : (univ.filter fun p : (ZMod L × ZMod L) × Bool ↦ ((a, b), false) ∈
        plaquetteLinks p.1) = {(a, b), (a, b - 1)} ×ˢ univ := by
      ext p
      simp [mem_plaquetteLinks_false]
    rw [e, card_product, card_pair (by simp [Prod.ext_iff, eq_sub_iff_add_eq])]
    rfl
  · have e : (univ.filter fun p : (ZMod L × ZMod L) × Bool ↦ ((a, b), true) ∈
        plaquetteLinks p.1) = {(a, b), (a - 1, b)} ×ˢ univ := by
      ext p
      simp [mem_plaquetteLinks_true]
    rw [e, card_product, card_pair (by simp [Prod.ext_iff, eq_sub_iff_add_eq])]
    rfl

/-- The link set of `linkPart` from the parity of the starting vertex and the direction. -/
theorem linkPart_eq_linkPart_iff (hL : 2 ∣ L) (e e' : (ZMod L × ZMod L) × Bool) :
    linkPart hL e = linkPart hL e' ↔
      plaquetteParity hL e.1 = plaquetteParity hL e'.1 ∧ e.2 = e'.2 := by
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

/-- The torus has `2 L²` links. -/
theorem card_links_torus [NeZero L] :
    (Fintype.card ((ZMod L × ZMod L) × Bool) : ℝ) = 2 * L ^ 2 := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
  push_cast
  ring

/-! ### The bounds -/

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L] (hL : 2 ∣ L)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (ZMod L × ZMod L)]

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => model c hL elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => torusSystem c hL

set_option quotPrecheck false in
/-- The largest norm of an electric term. -/
local notation "ε₀" => ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖

set_option quotPrecheck false in
/-- The largest norm of a magnetic term. -/
local notation "β₀" => ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖

variable (hL2 : 2 < L) {cls : (ZMod L × ZMod L) × Bool → Fin 4}
  (hcls : ∀ e e', cls e = cls e' ↔ linkPart hL e = linkPart hL e')
include hL2 hcls

omit [NeZero L] [LinearOrder (ZMod L × ZMod L)] in
/-- Two links of one class with a common end point are equal. -/
theorem eq_of_gaugeMatterClass_eq (v : ZMod L × ZMod L) (e e' : (ZMod L × ZMod L) × Bool)
    (he : (squareTorus L).src e = v ∨ (squareTorus L).dst e = v)
    (he' : (squareTorus L).src e' = v ∨ (squareTorus L).dst e' = v) (h : cls e = cls e') :
    e = e' :=
  have : Fact (1 < L) := ⟨by omega⟩
  linkPart_injOn hL v ((torusLinks_iff v e).mpr he) ((torusLinks_iff v e').mpr he')
    ((hcls e e').mp h)

/-- **The gauge–matter parts of the source are perfect matchings of the even torus**: for
`L > 2` even and classes `cls` with the link sets of `linkPart` (the links of one direction
starting at even or at odd vertices, arXiv:1804.02082, line 401), every vertex is an end point of
exactly one bond of each class, different bonds have different end points, and three pairwise
meeting bonds share an end point. -/
theorem isMatchingSplitting_model : IsMatchingSplitting ((𝕂).bondVertices Prod.fst) cls :=
  isMatchingSplitting_latticeModel c elec helec lamGM (plaquetteParity_src_ne_dst hL)
    (fun _ _ ↦ eq_of_torus_pair_eq hL2) (eq_of_gaugeMatterClass_eq hL hL2 hcls) fun v ↦ by
      have : Fact (1 < L) := ⟨by omega⟩
      refine (congrArg card (ext fun e ↦ ?_)).trans
        (List.toFinset_card_of_nodup (nodup_torusLinks v))
      simpa only [mem_filter, mem_univ, true_and, List.mem_toFinset] using (torusLinks_iff v e).symm

variable (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hlamE hm helecH in
/-- **The first-order Trotter error of the model in closed form**: on the even `L × L` torus
with `L > 2` and the four gauge–matter parts of the source (in any order),
`‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4 ε β + λ_GM ε + M λ_GM + (3/2) λ_GM²)` with
`𝒩_links = 2L²`, `ε` and `β` the largest norms of the electric and magnetic terms. This is
`firstordertrott` of arXiv:1804.02082 (lines 567–573) for `d = 2` and `d_U = 1`, with the
gauge–matter constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`. -/
theorem norm_exp_sub_trotter_le_closedForm (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.lieEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _).reverse t N‖ ≤
      t ^ 2 * (2 * L ^ 2) / N *
        (4 * ε₀ * β₀ + ‖lamGM‖ * ε₀ + ‖m‖ * ‖lamGM‖ + 3 / 2 * ‖lamGM‖ ^ 2) := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine (norm_exp_sub_trotter_le_card_links c elec helec lamGM (plaquetteParity_src_ne_dst hL)
    (fun _ _ ↦ eq_of_torus_pair_eq hL2) (isPlaquetteReversal_orientedPlaquette lamB) hlamE hm
    helecH (eq_of_gaugeMatterClass_eq hL hL2 hcls)
    (fun e ↦ (card_filter_mem_links_orientedPlaquette e).le) t hN).trans_eq ?_
  rw [card_links_torus]
  push_cast
  ring

include hlamE hm helecH in
/-- **The second-order Trotter error of the model with the constants of the source**: on the
even `L × L` torus with `L > 2` and the four gauge–matter parts of the source (in any order),
`N` steps of the symmetric product formula differ from `e^{-iHt}` by at most
`|t|³ 𝒩_links/(6N²) (32 β ε² + 16 β² ε + 8 β ε λ_GM + 14 ε λ_GM² + ε² λ_GM + 2 ε M λ_GM
+ 8 M λ_GM² + M² λ_GM + (17/2) λ_GM³)` with `𝒩_links = 2L²`. This is `secondordertrott` of
arXiv:1804.02082 (lines 579–586) for `d = 2`, `d_U = 1`, with all its coefficients, including
`16 (d - 1)² = 16` of `β² ε` (line 1160) and `(2d - 1)((4d - 1)/3 + 1/2) = 17/2` of `λ_GM³`
(lines 1171–1180), plus the two triples `8 β ε λ_GM` and `2 ε M λ_GM` that the source omits
(lines 1157–1164). -/
theorem norm_exp_sub_symmetricTrotter_le_closedForm (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.strangEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _) t N‖ ≤
      |t| ^ 3 * (2 * L ^ 2) / (6 * N ^ 2) *
        (32 * β₀ * ε₀ ^ 2 + 16 * β₀ ^ 2 * ε₀ + 8 * β₀ * ε₀ * ‖lamGM‖ + 14 * ε₀ * ‖lamGM‖ ^ 2 +
          ε₀ ^ 2 * ‖lamGM‖ + 2 * ε₀ * ‖m‖ * ‖lamGM‖ + 8 * ‖m‖ * ‖lamGM‖ ^ 2 +
          ‖m‖ ^ 2 * ‖lamGM‖ + 17 / 2 * ‖lamGM‖ ^ 3) := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine (norm_exp_sub_symmetricTrotter_le_card_links c elec helec lamGM
    (plaquetteParity_src_ne_dst hL) (fun _ _ ↦ eq_of_torus_pair_eq hL2)
    (isPlaquetteReversal_orientedPlaquette lamB) hlamE hm helecH
    (eq_of_gaugeMatterClass_eq hL hL2 hcls)
    (fun e ↦ (card_filter_mem_links_orientedPlaquette e).le) card_links_orientedPlaquette
    (.inl (isMatchingSplitting_model c hL elec helec lamE lamB lamGM m hL2 hcls).mul_card_class)
    t hN).trans_eq ?_
  rw [card_links_torus]
  push_cast
  ring

end FiniteGroupFermion

end LGT

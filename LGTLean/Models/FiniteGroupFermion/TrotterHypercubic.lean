/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Hypercubic
import LGTLean.Models.FiniteGroupFermion.LatticeTrotter

/-!
# The Trotter bounds on the hypercubic torus in closed form

For the model of `LGTLean.Models.FiniteGroupFermion.Hypercubic` on the periodic hypercubic
lattice `(ℤ_L)^d`, `L` even and `L > 2`, with the `2d` gauge–matter parts of arXiv:1804.02082
(the links of one direction starting at even or at odd vertices, line 401 and `Trott`,
line 560, in any order), the bounds of `LGTLean.Models.FiniteGroupFermion.LatticeTrotter` hold
with `𝒩_links = d L^d`: every plaquette has four links, every link lies in `4(d - 1)` plaquette
terms, and the `2d` classes of links are perfect matchings.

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
those of `LGTLean.Models.FiniteGroupFermion.TrotterClosedForm`.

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

set_option quotPrecheck false in
/-- The largest norm of an electric term. -/
local notation "ε₀" => ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖

set_option quotPrecheck false in
/-- The largest norm of a magnetic term. -/
local notation "β₀" => ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖

variable (hL2 : 2 < L) {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
  (hcls : ∀ e e', cls e = cls e' ↔
    e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1)
include hL2 hcls

/-- **The gauge–matter parts of the source are perfect matchings of the hypercubic torus**: for
`L > 2` even and classes `cls` with the link sets of the source (the links of one direction
starting at even or at odd vertices, arXiv:1804.02082, line 401), every vertex is an end point
of exactly one bond of each of the `2d` classes, different bonds have different end points, and
three pairwise meeting bonds share an end point. -/
theorem isMatchingSplitting_hypercubicModel :
    IsMatchingSplitting ((𝕂).bondVertices Prod.fst) cls :=
  have : Fact (1 < L) := ⟨by omega⟩
  isMatchingSplitting_latticeModel c elec helec lamGM (hypercubicParity_src_ne_dst hL)
    (fun _ _ ↦ eq_of_hypercubic_pair_eq hL2)
    (fun _ e e' he he' h ↦ eq_of_hypercubicParity_eq hL he he' ((hcls e e').mp h).1
      ((hcls e e').mp h).2) card_filter_hypercubic_ends

variable (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

include hlamE hm helecH in
/-- **The first-order Trotter error on the hypercubic torus in closed form**: on the periodic
hypercubic lattice `(ℤ_L)^d` with `L > 2` even and the `2d` gauge–matter parts of the source
(in any order), `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε + M λ_GM
+ (2d - 1)/2 λ_GM²)` with `𝒩_links = d L^d`, `ε` and `β` the largest norms of the electric and
magnetic terms. This is `firstordertrott` of arXiv:1804.02082 (lines 567–573) for `d_U = 1`,
with the gauge–matter constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`. -/
theorem norm_exp_sub_trotter_le_hypercubic (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.lieEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _).reverse t N‖ ≤
      t ^ 2 * (d * L ^ d) / N *
        (4 * (d - 1) * ε₀ * β₀ + ‖lamGM‖ * ε₀ + ‖m‖ * ‖lamGM‖ +
          (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine (norm_exp_sub_trotter_le_card_links c elec helec lamGM (hypercubicParity_src_ne_dst hL)
    (fun _ _ ↦ eq_of_hypercubic_pair_eq hL2) (isPlaquetteReversal_hypercubic G lamB) hlamE hm
    helecH (fun _ e e' he he' h ↦ eq_of_hypercubicParity_eq hL he he' ((hcls e e').mp h).1
      ((hcls e e').mp h).2)
    (fun e ↦ (card_filter_mem_links_hypercubicPlaquette e).le) t hN).trans_eq ?_
  rw [card_links_hypercubic]
  rcases cast_four_mul_sub_one d with hd | hd
  · rw [hd]
    push_cast
    ring
  · simp [hd]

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
theorem norm_exp_sub_symmetricTrotter_le_hypercubic (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.strangEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _) t N‖ ≤
      |t| ^ 3 * (d * L ^ d) / (6 * N ^ 2) *
        ((d - 1) * (32 * β₀ * ε₀ ^ 2 + 8 * β₀ * ε₀ * ‖lamGM‖ + 16 * (d - 1) * β₀ ^ 2 * ε₀) +
          2 * ε₀ * ‖m‖ * ‖lamGM‖ + 2 * (4 * d - 1) * ε₀ * ‖lamGM‖ ^ 2 + ε₀ ^ 2 * ‖lamGM‖ +
          4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3) := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine (norm_exp_sub_symmetricTrotter_le_card_links c elec helec lamGM
    (hypercubicParity_src_ne_dst hL) (fun _ _ ↦ eq_of_hypercubic_pair_eq hL2)
    (isPlaquetteReversal_hypercubic G lamB) hlamE hm helecH
    (fun _ e e' he he' h ↦ eq_of_hypercubicParity_eq hL he he' ((hcls e e').mp h).1
      ((hcls e e').mp h).2)
    (fun e ↦ (card_filter_mem_links_hypercubicPlaquette e).le)
    (fun p ↦ card_links_hypercubicPlaquette _ p.2.2)
    (.inl (isMatchingSplitting_hypercubicModel c hL elec helec lamE lamB lamGM m hL2
      hcls).mul_card_class) t hN).trans_eq ?_
  rw [card_links_hypercubic]
  rcases cast_four_mul_sub_one d with hd | hd
  · rw [hd]
    push_cast
    ring
  · simp [hd]

end FiniteGroupFermion

end LGT

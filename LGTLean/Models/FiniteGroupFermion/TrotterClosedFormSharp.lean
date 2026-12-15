/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.TrotterClosedForm
import LGTLean.Reduction.Digital.TrotterVanishing

/-!
# The second-order Trotter bound of a finite gauge group with staggered fermions, sharp count

`LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_closedForm` counts every triple of
meeting local terms, and so carries the coefficients `40` of `β² ε` and `21/2` of `λ_GM³`
against the `16` and `17/2` of `secondordertrott` of arXiv:1804.02082 (lines 579–586) at
`d = 2`, `d_U = 1`. Leaving out the triples whose nested commutators vanish
(`LGTLean.Reduction.Digital.TrotterVanishing`), the plaquettes `p'` not containing the link `e`
of `[[B_p, E_e], B_{p'}]` and the third bonds at the common vertex of two bonds, the count on the
`L × L` torus, `L` even and `L > 2`, gives
`‖e^{-iHt} - 𝒰_{2,N}(t)‖ ≤ |t|³ 𝒩_links/(6N²) (32 β ε² + 16 β² ε + 8 β ε λ_GM + 14 ε λ_GM²
+ ε² λ_GM + 2 ε M λ_GM + 8 M λ_GM² + M² λ_GM + (17/2) λ_GM³)` with `𝒩_links = 2L²`. Every
coefficient of `secondordertrott` is reproduced; the terms `β ε λ_GM` and `ε M λ_GM` are the
triples `[[H_B, H_E], H_GM]` and `[[H_E, H_GM], H_M]`, which the source omits and which do not
vanish.

Here `ε` and `β` are the largest norms of the electric and the magnetic terms
(`λ_E max_j |f(j)|` and `λ_B` in the source), and `M`, `λ_GM` the norms of the mass and of the
coupling.

**Local fix (omitted triples):** the bound contains the triples `β ε λ` and `ε M λ` that the
source omits. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

**Scope restriction (finite groups, one-dimensional representation, even torus with `L > 2`):**
the source states the bounds for `U(1)` and `SU(2)` on a cubic lattice of any dimension; here
the group is finite, the representation a character (`d_U = 1`) and the lattice the `L × L`
torus with `L` even and `L > 2`. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `LGT.FiniteGroupFermion.card_filter_mem_links_plaquette_model` — every link lies in four
  plaquette terms.
* `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_closedForm_sharp` — the second-order
  bound with the constants of the source.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {L : ℕ}

/-- **A link of the torus lies in two plaquettes**, for `L > 1`: the plaquettes at `w` and at
`w - 2̂` for a horizontal link `(w, 1)`, at `w` and at `w - 1̂` for a vertical one
(arXiv:1804.02082, line 1150, at `d = 2`). -/
theorem card_filter_mem_plaquetteLinks [Fact (1 < L)] (e : (ZMod L × ZMod L) × Bool) :
    (univ.filter fun w ↦ e ∈ plaquetteLinks w).card = 2 := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    intro h0
    have := (Fact.out : 1 < L)
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 L).mp (by exact_mod_cast h0))
    omega
  have p : ∀ x : ZMod L, x ≠ x - 1 := fun x h ↦ h1 (by linear_combination h)
  obtain ⟨⟨a, b⟩, _ | _⟩ := e
  · have e : (univ.filter fun w ↦ ((a, b), false) ∈ plaquetteLinks w) = {(a, b), (a, b - 1)} := by
      ext w
      simp [mem_plaquetteLinks_false]
    rw [e, Finset.card_pair (by simp [Prod.ext_iff, p])]
  · have e : (univ.filter fun w ↦ ((a, b), true) ∈ plaquetteLinks w) = {(a, b), (a - 1, b)} := by
      ext w
      simp [mem_plaquetteLinks_true]
    rw [e, Finset.card_pair (by simp [Prod.ext_iff, p])]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L] (hL : 2 ∣ L)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (ZMod L × ZMod L)]

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => model c hL elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => torusSystem c hL

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **Every link of the model lies in four plaquette terms**, the two plaquettes through it in
both orientations, for `L > 1`: the `4(d - 1)` plaquette terms through a link of
arXiv:1804.02082, line 1160, at `d = 2`. -/
theorem card_filter_mem_links_plaquette_model [Fact (1 < L)] (e : (ZMod L × ZMod L) × Bool) :
    (univ.filter fun p ↦ e ∈ ((𝕂).plaquette p).2.links).card = 4 := by
  simp only [links_plaquette_model]
  have h : (univ.filter fun p : (ZMod L × ZMod L) × Bool ↦ e ∈ plaquetteLinks p.1) =
      (univ.filter fun w ↦ e ∈ plaquetteLinks w) ×ˢ univ := by
    ext
    simp
  rw [h, Finset.card_product, card_filter_mem_plaquetteLinks]
  rfl

variable [Fact (1 < L)]

/-- The end points of the unitary bond of a link are the end points of its bond term. -/
theorem verts_torusBond_eq_bondVertices :
    (fun l ↦ (torusBond c hL lamGM l).verts) = (𝕂).bondVertices Prod.fst := by
  funext l
  ext v
  rw [bondVertices_model]
  simp [UnitaryBond.verts, linkBond]

variable (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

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
theorem norm_exp_sub_symmetricTrotter_le_closedForm_sharp (hL2 : 2 < L)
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
          16 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) ^ 2 *
            (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) +
          8 * (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
            (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ +
          14 * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖lamGM‖ ^ 2 +
          (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ^ 2 * ‖lamGM‖ +
          2 * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) * ‖m‖ * ‖lamGM‖ +
          8 * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ + 17 / 2 * ‖lamGM‖ ^ 3) := by
  have h := KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested (K := 𝕂)
    (grp := Prod.fst) cls (fun v ↦ isJWString_parity c _) (fun v ↦ isCAR c _)
    (star_jwAnnihilation (isSelfAdjointString c hL) (isAdjointMatter c hL))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal c hL)) (torusBond c hL lamGM)
    (bondTerm_model c hL elec helec lamE lamB lamGM m)
    (fun _ _ h ↦ eq_of_verts_torusBond_eq c hL lamGM hL2 h)
    (fun l l' l'' ↦ UnitaryBond.inter_nonempty_of_coloring (plaquetteParity hL)
      (fun e ↦ plaquetteParity_src_ne_dst hL e) l l' l'')
    (mass_model c hL elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis c hL))
    (isHermitian_magnetic c hL elec helec lamE lamB lamGM m)
    (isHermitian_electric c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (isHermitian_mass c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (norm_electric_le_iSup c hL elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup c hL elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_staggeredSign_le hL m) (fun _ ↦ le_rfl) t hN
  refine h.trans_eq ?_
  rw [verts_torusBond_eq_bondVertices c hL elec helec lamE lamB lamGM m,
    KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_eq (𝕂) Prod.fst cls _ _ _ _ _
      (card_links_plaquette_model c hL elec helec lamE lamB lamGM m)
      (card_filter_mem_links_plaquette_model c hL elec helec lamE lamB lamGM m)
      (bondLinks_model c hL elec helec lamE lamB lamGM m)
      (by convert isMatchingSplitting_model c hL elec helec lamE lamB lamGM m hL2 hcls),
    Fintype.card_unit, card_links_torus, card_vertices_torus]
  ring

end FiniteGroupFermion

end LGT

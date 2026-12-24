/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.TrotterHypercubic
import LGTLean.Reduction.Digital.TrotterLatticeObservable
import LGTLean.Reduction.OneComponentNorms

/-!
# Trotter errors of Wilson loops and mesons on the hypercubic lattices

The digital simulation of a finite gauge group with staggered fermions, `H = λ_E Σ_e Π_e + M Σ_x
(-1)^x ψ†_x ψ_x + Σ_□ (λ_B Tr U_□ + h.c.) + λ_GM Σ_e (ψ†_x U_e ψ_y + h.c.)`, on the periodic
hypercubic lattice `(ℤ_L)^d`, `L > 2` even, and on `{0, …, L - 1}^d` with open boundary conditions,
for any `d` and `L`. Let `J` be at least the norms of the electric and of the magnetic terms, `|M|`
and `|λ_GM|`, let `G = (4 d + 2) J`, and let `𝒮` be a product formula of order `p ≥ 1` over the
parts `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}` with `∑_{j : k_j = k} |a_j| ≤ c` for every part. For
`N ≥ 8 G c |t|` steps the error in the Heisenberg picture

* of a Wilson loop with `ℓ` links is at most `ℓ J B(t, N)`,
* of a meson string `ψ†_x W(γ) ψ_y` along a path with `ℓ` links is at most
  `(ℓ + 4 d + 2) J B(t, N)`,

with `B(t, N) = 2 c p! (2 G c)^p |t|^{p+1}/N^p min (e^{8 G c |t|}) (e v_d(G |t|))` and
`v_d(r) = (4 d² + 1) d! (8/5)^{d+1} (6 + 6 e r)^d` (`LGT.hypercubicConeVolume`). The number of
vertices does not appear, and the error is polynomial in time: for long times it is of the order of
`|t|^{p+d+1}/N^p`. Suzuki's formulas `𝒮_{2k+2}` over the parts in any order satisfy the hypotheses
with `p = 2 k + 2` and `c = (7/3)^k`, by
`LGT.GaugeSystem.KogutSusskind.isOrder_suzuki_fermionicParts` and
`ProductFormula.weight_suzuki_le`.

The bounds on the evolution operator of `LGTLean.Models.FiniteGroupFermion.TrotterHypercubic` are
proportional to the number of links of the lattice.

**Scope restriction (finite groups, one-dimensional representation):** the source of the model
treats `U(1)` and `SU(2)`; here the group is finite and the representation a character (`d_U = 1`).
Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

Sources: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, lines 150–188, 395–401 and
`Trott` (line 560), for the model and the splitting; Childs, Su, Tran, Wiebe and Zhu,
arXiv:1912.08854, `local-observable.tex`, for the question. Neither states the bound for a lattice
gauge theory.

## Main results

* `LGT.FiniteGroupFermion.norm_heisenberg_wilsonLoop_le_hypercubic`,
  `LGT.FiniteGroupFermion.norm_heisenberg_meson_le_hypercubic` — the periodic lattice.
* `LGT.FiniteGroupFermion.norm_heisenberg_wilsonLoop_le_hypercubicOpen`,
  `LGT.FiniteGroupFermion.norm_heisenberg_meson_le_hypercubicOpen` — the open lattice.
-/

open Finset NormedSpace ProductFormula
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

/-! ### Bipartite lattices with square plaquettes -/

section Lattice

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) (Λ : Lattice V E)
  (π : V → ZMod 2)

/-- The reverse link variables are the adjoints of the link variables. -/
theorem isAdjointLink : (latticeSystem c Λ π).IsAdjointLink := fun e a b ↦
  conjTranspose_U_apply (isGroupElementBasis c Λ π) (isLinkDiagonal c Λ π)
    (charRep_mem_unitaryGroup c) e a b

/-- The link variables have norm at most one. -/
theorem norm_U_le_one (e : E) : ‖(latticeSystem c Λ π).U e () ()‖ ≤ 1 := by
  rw [U_apply_eq_diagonal (isGroupElementBasis c Λ π) (isLinkDiagonal c Λ π),
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q ↦
    entry_norm_bound_of_unitary (charRep_mem_unitaryGroup c _) () ()

variable [LinearOrder V]

/-- The annihilation operators have norm at most one. -/
theorem norm_matterEmb_ψ_le_one (v : V) :
    ‖(latticeSystem c Λ π).matterEmb v (((latticeSystem c Λ π).matter v).ψ ())‖ ≤ 1 := by
  have h1 := norm_matterEmb_number_le (S := latticeSystem c Λ π) (τ := fun _ ↦ parity ℂ)
    (fun _ ↦ isJWString_parity c _) (fun _ ↦ isCAR c _)
    (star_jwAnnihilation (isSelfAdjointString c Λ π) (isAdjointMatter c Λ π)) v
  rw [Matter.number, Finset.univ_unique, Finset.sum_singleton, map_mul,
    ← isAdjointMatter c Λ π v, CStarRing.norm_star_mul_self, Fintype.card_unit, Nat.cast_one] at h1
  exact abs_le_one_iff_mul_self_le_one.mpr h1 |>.trans' (le_abs_self _)

/-- A meson string has norm at most one. -/
theorem norm_meson_le_one {x y : V} (γ : Λ.Path x y) :
    ‖(latticeSystem c Λ π).fermionHopping (fun _ ↦ parity ℂ) γ‖ ≤ 1 :=
  norm_fermionHopping_le_one (isAdjointLink c Λ π) (norm_U_le_one c Λ π)
    (fun v ↦ (isJWString_parity c (staggeredCharge π v)).mul_self) (isSelfAdjointString c Λ π)
    (norm_matterEmb_ψ_le_one c Λ π) (isAdjointMatter c Λ π) γ

variable {elec : Module.End ℂ (G →₀ ℂ)}
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {lamE m : ℂ} (lamGM : ℂ) {ρ : P → P}
  (hρ : IsOrientationReversal G plaq β ρ) (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
  {d : ℕ} (hlinks : ∀ p, (plaq p).2.links.card = 4)
  (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 4 * (d - 1))
  {cls : E → Fin (2 * d)} (hcls : IsMatchingSplitting (fun e ↦ {Λ.src e, Λ.dst e}) cls)
  (hball : ∀ s, ManyBody.HasBallGrowth (SimpleGraph.overlapGraph (Λ.termEnds plaq)) s
    (3 ^ d * (4 * d ^ 2 + 1)) d)

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => latticeModel c Λ π elec helec plaq β lamE lamGM m

include hρ hlamE hm helecH hlinks hdeg hcls hball

/-- **The Trotter errors of Wilson loops and of meson strings** on a bipartite lattice with square
plaquettes, at most `4 (d - 1)` plaquette terms at a link, `2 d` classes of links that are
matchings, and at most `3^d (4 d² + 1) (1 + r)^d` terms within distance `r` of a given one: the
bounds of the module docstring. -/
theorem norm_heisenberg_le_lattice {J : ℝ} (hJE : (𝕂).electricNorm ≤ J)
    (hJB : (𝕂).magneticNorm ≤ J) (hJM : ‖m‖ ≤ J) (hJGM : ‖lamGM‖ ≤ J)
    {l : List (ℝ × Fin (2 * d + 3))} {w : ℝ} (hw : 0 ≤ w) (hl : ∀ k, weight l k ≤ w) {p : ℕ}
    (hp : 1 ≤ p) (hS : IsOrder (productFormula
      (fun k ↦ (-Complex.I) • (𝕂).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls k) l)
        ((-Complex.I) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) p) {t : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hN : 8 * ((4 * d + 2) * J) * w * |t| ≤ N) :
    (∀ {z : V} (γ : Λ.Path z z),
      ‖star (productFormula (fun k ↦ (-Complex.I) • (𝕂).fermionicParts (fun _ ↦ parity ℂ)
              Prod.fst cls k) l (t / N) ^ N) *
            (latticeSystem c Λ π).wilsonLoop γ *
            productFormula (fun k ↦ (-Complex.I) • (𝕂).fermionicParts (fun _ ↦ parity ℂ)
              Prod.fst cls k) l (t / N) ^ N -
          exp ((Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) *
            (latticeSystem c Λ π).wilsonLoop γ *
            exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
        2 * w * p ! * (2 * ((4 * d + 2) * J) * w) ^ p * (|t| ^ (p + 1) / N ^ p) *
          min (Real.exp (8 * ((4 * d + 2) * J) * w * |t|))
            (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) *
              (γ.links.card * J)) ∧
    ∀ {x y : V} (γ : Λ.Path x y),
      ‖star (productFormula (fun k ↦ (-Complex.I) • (𝕂).fermionicParts (fun _ ↦ parity ℂ)
              Prod.fst cls k) l (t / N) ^ N) *
            (latticeSystem c Λ π).fermionHopping (fun _ ↦ parity ℂ) γ *
            productFormula (fun k ↦ (-Complex.I) • (𝕂).fermionicParts (fun _ ↦ parity ℂ)
              Prod.fst cls k) l (t / N) ^ N -
          exp ((Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) *
            (latticeSystem c Λ π).fermionHopping (fun _ ↦ parity ℂ) γ *
            exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
        2 * w * p ! * (2 * ((4 * d + 2) * J) * w) ^ p * (|t| ^ (p + 1) / N ^ p) *
          min (Real.exp (8 * ((4 * d + 2) * J) * w * |t|))
            (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) *
              ((γ.links.card + 4 * d + 2) * J) := by
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by simpa [h] using hcls.card_ends e
  have hinj : Function.Injective fun e : E ↦
      @insert V (Finset V) (@Finset.instInsert V LinearOrder.toDecidableEq) (Λ.src e)
        {Λ.dst e} := by
    convert hcls.ends_injective
  replace hcls : @IsMatchingSplitting V E LinearOrder.toDecidableEq _ _
      (@Lattice.linkEnds V E LinearOrder.toDecidableEq Λ) cls := by
    unfold Lattice.linkEnds
    convert hcls
  replace hball : ∀ s, ManyBody.HasBallGrowth (@SimpleGraph.overlapGraph _ _
      LinearOrder.toDecidableEq (@Lattice.termEnds V E P LinearOrder.toDecidableEq Λ plaq)) s
        (3 ^ d * (4 * d ^ 2 + 1)) d := by
    convert hball
  have hb := hasUnitaryBonds_latticeModel (plaq := plaq) (β := β) (lamE := lamE) (m := m) c Λ π
    helec lamGM hloop hinj
  have hterm := fermionicTerm_latticeModel_swap c Λ π helec lamGM hρ hlamE hm helecH
  have hE : ∀ e, IsSelfAdjoint ((latticeSystem c Λ π).linkEmb e ((𝕂).electric e)) := fun e ↦
    (hterm (.inl e)).symm
  have hM : ∀ v, IsSelfAdjoint ((latticeSystem c Λ π).matterEmb v ((𝕂).mass v)) := fun v ↦
    (hterm (.inr (.inl v))).symm
  have hJ0 : 0 ≤ J := (norm_nonneg m).trans hJM
  have hJ : ∀ a, ‖(𝕂).splitTerm (fun _ ↦ parity ℂ) Prod.fst a‖ ≤ J := by
    rintro (p | e | v | e)
    · exact ((𝕂).norm_magnetic_le p).trans hJB
    · exact ((𝕂).norm_electric_le e).trans hJE
    · change ‖(latticeSystem c Λ π).matterEmb v ((𝕂).mass v)‖ ≤ J
      rw [hb.mass_eq, map_smul, norm_smul]
      refine (mul_le_mul_of_nonneg_left (norm_matterEmb_number_le hb.isJWString hb.isCAR
        hb.star_jwAnnihilation v) (norm_nonneg _)).trans ?_
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (norm_mul_staggeredSign_le π m v).trans hJM
    · change ‖(𝕂).bondTerm (fun _ ↦ parity ℂ) Prod.fst e‖ ≤ J
      rw [hb.bondTerm_eq]
      refine (norm_unitaryBondTerm_le hb.isJWString hb.isCAR hb.star_jwAnnihilation
        hb.isCoefficientAlgebra _).trans ?_
      simpa [linkBond] using hJGM
  have hHB := KogutSusskind.isSelfAdjoint_magnetic _ hterm hρ.involutive
  have hbl := KogutSusskind.bondLinks_linkHopping (S := latticeSystem c Λ π) (fun _ ↦ lamE • elec)
    (fun _ ↦ Subalgebra.smul_mem _ helec _) (fun v ↦ (m * staggeredSign π v) • number ℂ)
    (fun _ ↦ Subalgebra.smul_mem _ (number_mem_invariants c _) _) plaq β (fun _ ↦ lamGM)
    (fun _ ↦ star lamGM)
  have hbv := KogutSusskind.bondVertices_linkHopping (S := latticeSystem c Λ π)
    (fun _ ↦ lamE • elec) (fun _ ↦ Subalgebra.smul_mem _ helec _)
    (fun v ↦ (m * staggeredSign π v) • number ℂ)
    (fun _ ↦ Subalgebra.smul_mem _ (number_mem_invariants c _) _) plaq β (fun _ ↦ lamGM)
    (fun _ ↦ star lamGM)
  have hvol : 0 ≤ hypercubicConeVolume d ((4 * d + 2) * J * |t|) := by
    unfold hypercubicConeVolume
    positivity
  refine ⟨fun γ ↦ ?_, fun γ ↦ ?_⟩
  · refine (hb.norm_heisenberg_wilsonLoop_le_of_lattice (isAdjointLink c Λ π) hE hM hHB hJ0 hJ hbl
      (fun _ ↦ rfl) hlinks hdeg hcls hball hw hl hp hS hN0 hN γ).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) ?_) (by positivity)
    exact norm_wilsonLoop_le_one (isAdjointLink c Λ π) (norm_U_le_one c Λ π) γ
  · refine (hb.norm_heisenberg_fermionHopping_le_of_lattice (isAdjointLink c Λ π) hE hM hHB hJ0 hJ
      hbl (fun _ ↦ rfl) hlinks hdeg hcls hball hw hl hp hS hbv hN0 hN γ).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (norm_meson_le_one c Λ π γ)) (by positivity)

end Lattice

/-! ### The periodic lattice -/

section Periodic

variable {L d : ℕ} [NeZero L] (hL : 2 ∣ L) {G : Type*} [Group G] [Fintype G]
  [DecidableEq G] (c : G →* ℂˣ) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (Fin d → ZMod L)] (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
include hlamE hm helecH

/-- The gauge system of the model. -/
local notation "𝕊ₚ" => latticeSystem c (hypercubicTorus L d) (hypercubicParity hL)

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂ₚ" => hypercubicModel (d := d) c hL elec helec lamE lamB lamGM m

/-- **The Trotter error of a Wilson loop on the periodic hypercubic lattice `(ℤ_L)^d`, `L > 2`
even**, along a path `γ` with `ℓ` links: with `G = (4 d + 2) J`, `N ≥ 8 G w |t|` steps of a product
formula of order `p` over the parts `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}` change its Heisenberg
evolution by at most `2 w p! (2 G w)^p |t|^{p+1}/N^p min (e^{8 G w |t|}) (e v_d(G |t|)) ℓ J`, where
`w` bounds the weights of the formula and `v_d(r) = (4 d² + 1) d! (8/5)^{d+1} (6 + 6 e r)^d`. The
number of vertices of the lattice does not appear. The parts are those of arXiv:1804.02082, line 401
and `Trott` (line 560). -/
theorem norm_heisenberg_wilsonLoop_le_hypercubic (hL2 : 2 < L)
    {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1)
    {J : ℝ} (hJE : (𝕂ₚ).electricNorm ≤ J)
    (hJB : (𝕂ₚ).magneticNorm ≤ J) (hJM : ‖m‖ ≤ J) (hJGM : ‖lamGM‖ ≤ J)
    {l : List (ℝ × Fin (2 * d + 3))} {w : ℝ} (hw : 0 ≤ w) (hl : ∀ k, weight l k ≤ w) {p : ℕ}
    (hp : 1 ≤ p) (hS : IsOrder (productFormula
      (fun k ↦ (-Complex.I) • (𝕂ₚ).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls k) l)
        ((-Complex.I) • (𝕂ₚ).fermionicHamiltonian (fun _ ↦ parity ℂ)) p) {t : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hN : 8 * ((4 * d + 2) * J) * w * |t| ≤ N)
    {z : Fin d → ZMod L} (γ : (hypercubicTorus L d).Path z z) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • (𝕂ₚ).fermionicParts (fun _ ↦ parity ℂ)
            Prod.fst cls k) l (t / N) ^ N) *
          (𝕊ₚ).wilsonLoop γ *
          productFormula (fun k ↦ (-Complex.I) • (𝕂ₚ).fermionicParts (fun _ ↦ parity ℂ)
            Prod.fst cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • (𝕂ₚ).fermionicHamiltonian (fun _ ↦ parity ℂ)) *
          (𝕊ₚ).wilsonLoop γ *
          exp ((-Complex.I * t) • (𝕂ₚ).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
      2 * w * p ! * (2 * ((4 * d + 2) * J) * w) ^ p * (|t| ^ (p + 1) / N ^ p) *
        min (Real.exp (8 * ((4 * d + 2) * J) * w * |t|))
          (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) *
            (γ.links.card * J) := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact (norm_heisenberg_le_lattice c _ _ helec lamGM (isOrientationReversal_hypercubic G lamB)
    hlamE hm helecH (fun p ↦ card_links_hypercubicPlaquette _ p.2.property)
    (fun e ↦ (card_filter_mem_links_hypercubicPlaquette e).le)
    (isMatchingSplitting_hypercubic hL hL2 hcls) hasBallGrowth_termEnds_hypercubic
    hJE hJB hJM hJGM hw hl hp hS hN0 hN).1 γ

/-- **The Trotter error of a meson string `ψ†_x W(γ) ψ_y` on the periodic hypercubic lattice
`(ℤ_L)^d`, `L > 2` even**, along a path `γ` with `ℓ` links: with `G = (4 d + 2) J`, `N ≥ 8 G w |t|`
steps of a product formula of order `p` over the parts `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}`
change its Heisenberg evolution by at most `2 w p! (2 G w)^p |t|^{p+1}/N^p min (e^{8 G w |t|}) (e
v_d(G |t|)) (ℓ + 4 d + 2) J`, where `w` bounds the weights of the formula and
`v_d(r) = (4 d² + 1) d! (8/5)^{d+1} (6 + 6 e r)^d`. The number of vertices of the lattice does not
appear. The parts are those of arXiv:1804.02082, line 401 and `Trott` (line 560). -/
theorem norm_heisenberg_meson_le_hypercubic (hL2 : 2 < L)
    {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1)
    {J : ℝ} (hJE : (𝕂ₚ).electricNorm ≤ J)
    (hJB : (𝕂ₚ).magneticNorm ≤ J) (hJM : ‖m‖ ≤ J) (hJGM : ‖lamGM‖ ≤ J)
    {l : List (ℝ × Fin (2 * d + 3))} {w : ℝ} (hw : 0 ≤ w) (hl : ∀ k, weight l k ≤ w) {p : ℕ}
    (hp : 1 ≤ p) (hS : IsOrder (productFormula
      (fun k ↦ (-Complex.I) • (𝕂ₚ).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls k) l)
        ((-Complex.I) • (𝕂ₚ).fermionicHamiltonian (fun _ ↦ parity ℂ)) p) {t : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hN : 8 * ((4 * d + 2) * J) * w * |t| ≤ N)
    {x y : Fin d → ZMod L} (γ : (hypercubicTorus L d).Path x y) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • (𝕂ₚ).fermionicParts (fun _ ↦ parity ℂ)
            Prod.fst cls k) l (t / N) ^ N) *
          (𝕊ₚ).fermionHopping (fun _ ↦ parity ℂ) γ *
          productFormula (fun k ↦ (-Complex.I) • (𝕂ₚ).fermionicParts (fun _ ↦ parity ℂ)
            Prod.fst cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • (𝕂ₚ).fermionicHamiltonian (fun _ ↦ parity ℂ)) *
          (𝕊ₚ).fermionHopping (fun _ ↦ parity ℂ) γ *
          exp ((-Complex.I * t) • (𝕂ₚ).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
      2 * w * p ! * (2 * ((4 * d + 2) * J) * w) ^ p * (|t| ^ (p + 1) / N ^ p) *
        min (Real.exp (8 * ((4 * d + 2) * J) * w * |t|))
          (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) *
            ((γ.links.card + 4 * d + 2) * J) := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact (norm_heisenberg_le_lattice c _ _ helec lamGM (isOrientationReversal_hypercubic G lamB)
    hlamE hm helecH (fun p ↦ card_links_hypercubicPlaquette _ p.2.property)
    (fun e ↦ (card_filter_mem_links_hypercubicPlaquette e).le)
    (isMatchingSplitting_hypercubic hL hL2 hcls) hasBallGrowth_termEnds_hypercubic
    hJE hJB hJM hJGM hw hl hp hS hN0 hN).2 γ

end Periodic

/-! ### The open lattice -/

section Open

variable {L d : ℕ} {G : Type*} [Group G] [Fintype G]
  [DecidableEq G] (c : G →* ℂˣ) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (Fin d → Fin L)] (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
include hlamE hm helecH

/-- The gauge system of the model. -/
local notation "𝕊ₒ" => latticeSystem c (hypercubicOpen L d) hypercubicOpenParity

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂ₒ" => hypercubicOpenModel (L := L) (d := d) c elec helec lamE lamB lamGM m

/-- **The Trotter error of a Wilson loop on the lattice `{0, …, L - 1}^d` with open boundary
conditions, for every `d` and `L`**, along a path `γ` with `ℓ` links: with `G = (4 d + 2) J`,
`N ≥ 8 G w |t|` steps of a product formula of order `p` over the parts
`H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}` change its Heisenberg evolution by at most `2 w p! (2 G w)^p
|t|^{p+1}/N^p min (e^{8 G w |t|}) (e v_d(G |t|)) ℓ J`, where `w` bounds the weights of the formula
and `v_d(r) = (4 d² + 1) d! (8/5)^{d+1} (6 + 6 e r)^d`. The number of vertices of the lattice does
not appear. The parts are those of arXiv:1804.02082, line 401 and `Trott` (line 560). -/
theorem norm_heisenberg_wilsonLoop_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.val.2 = e'.val.2 ∧ hypercubicOpenParity e.val.1 = hypercubicOpenParity e'.val.1)
    {J : ℝ} (hJE : (𝕂ₒ).electricNorm ≤ J)
    (hJB : (𝕂ₒ).magneticNorm ≤ J) (hJM : ‖m‖ ≤ J) (hJGM : ‖lamGM‖ ≤ J)
    {l : List (ℝ × Fin (2 * d + 3))} {w : ℝ} (hw : 0 ≤ w) (hl : ∀ k, weight l k ≤ w) {p : ℕ}
    (hp : 1 ≤ p) (hS : IsOrder (productFormula
      (fun k ↦ (-Complex.I) • (𝕂ₒ).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls k) l)
        ((-Complex.I) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parity ℂ)) p) {t : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hN : 8 * ((4 * d + 2) * J) * w * |t| ≤ N)
    {z : Fin d → Fin L} (γ : (hypercubicOpen L d).Path z z) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • (𝕂ₒ).fermionicParts (fun _ ↦ parity ℂ)
            Prod.fst cls k) l (t / N) ^ N) *
          (𝕊ₒ).wilsonLoop γ *
          productFormula (fun k ↦ (-Complex.I) • (𝕂ₒ).fermionicParts (fun _ ↦ parity ℂ)
            Prod.fst cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parity ℂ)) *
          (𝕊ₒ).wilsonLoop γ *
          exp ((-Complex.I * t) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
      2 * w * p ! * (2 * ((4 * d + 2) * J) * w) ^ p * (|t| ^ (p + 1) / N ^ p) *
        min (Real.exp (8 * ((4 * d + 2) * J) * w * |t|))
          (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) *
            (γ.links.card * J) := by
  exact (norm_heisenberg_le_lattice c _ _ helec lamGM (isOrientationReversal_hypercubicOpen G lamB)
    hlamE hm helecH card_links_hypercubicOpenPlaquette
    card_filter_mem_links_hypercubicOpenPlaquette_le (isMatchingSplitting_hypercubicOpen hcls)
    hasBallGrowth_termEnds_hypercubicOpen
    hJE hJB hJM hJGM hw hl hp hS hN0 hN).1 γ

/-- **The Trotter error of a meson string `ψ†_x W(γ) ψ_y` on the lattice `{0, …, L - 1}^d` with open
boundary conditions, for every `d` and `L`**, along a path `γ` with `ℓ` links: with
`G = (4 d + 2) J`, `N ≥ 8 G w |t|` steps of a product formula of order `p` over the parts
`H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}` change its Heisenberg evolution by at most `2 w p! (2 G w)^p
|t|^{p+1}/N^p min (e^{8 G w |t|}) (e v_d(G |t|)) (ℓ + 4 d + 2) J`, where `w` bounds the weights of
the formula and `v_d(r) = (4 d² + 1) d! (8/5)^{d+1} (6 + 6 e r)^d`. The number of vertices of the
lattice does not appear. The parts are those of arXiv:1804.02082, line 401 and `Trott` (line 560).
-/
theorem norm_heisenberg_meson_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.val.2 = e'.val.2 ∧ hypercubicOpenParity e.val.1 = hypercubicOpenParity e'.val.1)
    {J : ℝ} (hJE : (𝕂ₒ).electricNorm ≤ J)
    (hJB : (𝕂ₒ).magneticNorm ≤ J) (hJM : ‖m‖ ≤ J) (hJGM : ‖lamGM‖ ≤ J)
    {l : List (ℝ × Fin (2 * d + 3))} {w : ℝ} (hw : 0 ≤ w) (hl : ∀ k, weight l k ≤ w) {p : ℕ}
    (hp : 1 ≤ p) (hS : IsOrder (productFormula
      (fun k ↦ (-Complex.I) • (𝕂ₒ).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls k) l)
        ((-Complex.I) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parity ℂ)) p) {t : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hN : 8 * ((4 * d + 2) * J) * w * |t| ≤ N)
    {x y : Fin d → Fin L} (γ : (hypercubicOpen L d).Path x y) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • (𝕂ₒ).fermionicParts (fun _ ↦ parity ℂ)
            Prod.fst cls k) l (t / N) ^ N) *
          (𝕊ₒ).fermionHopping (fun _ ↦ parity ℂ) γ *
          productFormula (fun k ↦ (-Complex.I) • (𝕂ₒ).fermionicParts (fun _ ↦ parity ℂ)
            Prod.fst cls k) l (t / N) ^ N -
        exp ((Complex.I * t) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parity ℂ)) *
          (𝕊ₒ).fermionHopping (fun _ ↦ parity ℂ) γ *
          exp ((-Complex.I * t) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
      2 * w * p ! * (2 * ((4 * d + 2) * J) * w) ^ p * (|t| ^ (p + 1) / N ^ p) *
        min (Real.exp (8 * ((4 * d + 2) * J) * w * |t|))
          (Real.exp 1 * hypercubicConeVolume d ((4 * d + 2) * J * |t|)) *
            ((γ.links.card + 4 * d + 2) * J) := by
  exact (norm_heisenberg_le_lattice c _ _ helec lamGM (isOrientationReversal_hypercubicOpen G lamB)
    hlamE hm helecH card_links_hypercubicOpenPlaquette
    card_filter_mem_links_hypercubicOpenPlaquette_le (isMatchingSplitting_hypercubicOpen hcls)
    hasBallGrowth_termEnds_hypercubicOpen
    hJE hJB hJM hJGM hw hl hp hS hN0 hN).2 γ

end Open

end FiniteGroupFermion

end LGT

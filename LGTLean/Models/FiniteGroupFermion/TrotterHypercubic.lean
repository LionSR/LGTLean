/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Hypercubic
import LGTLean.Models.FiniteGroupFermion.TrotterClosedForm

/-!
# The Trotter bounds on the periodic and the open hypercubic lattice

The bounds `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_lattice` and
`LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_lattice` for the models of
`LGTLean.Models.FiniteGroupFermion.Hypercubic`, with the `2d` gauge–matter parts of
arXiv:1804.02082 (the links of one direction starting at even or at odd vertices, line 401 and
`Trott`, line 560) in any order. Every plaquette has four links, every link lies in at most
`4(d - 1)` plaquette terms, and the `2d` classes of links are matchings.

* On the periodic lattice `(ℤ_L)^d`, `L` even and `L > 2`, `𝒩_links = d L^d` and the classes are
  perfect matchings.
* On the open lattice `{0, …, L - 1}^d`, for every `d` and `L`, `𝒩_links = d (L - 1) L^{d-1}`
  (line 587). For `d ≥ 2` or `L` odd the classes have `𝒩_links/(2d)` links each
  (`LGT.FiniteGroupFermion.two_mul_mul_card_filter_hypercubicOpenClass`). The remaining case is the
  open chain, `d = 1` with `L` even, where the class of even sources has `L/2` links and that of odd
  sources `L/2 - 1`; for at most two classes each pair of meeting links carries at most three
  triples, and the bound holds for any sizes of the classes. The sequence of the source (`sequence`,
  lines 520–522), read as the product of the first-order formula (lines 531–533), places the classes
  of odd sources first; the bounds do not depend on the order, so no hypothesis on it is stated.

**Local fix (constants of the nested commutators):** the second-order bound contains the
triples `β ε λ` and `ε M λ` that the source omits, and the first-order constant of `λ_GM²` is
twice the printed one. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

**Scope restriction (finite groups, one-dimensional representation):** the source states the
bounds for `U(1)` and `SU(2)` on a cubic lattice; here the group is finite and the representation a
character (`d_U = 1`). Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubic`,
  `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubic` — the periodic lattice.
* `LGT.FiniteGroupFermion.norm_suzukiFour_sub_exp_le_hypercubic` — the fourth-order formula on the
  periodic lattice.
* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubicOpen`,
  `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubicOpen` — the open lattice.
-/

open Finset ProductFormula
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem

variable {L d : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)

/-! ### The periodic lattice -/

section Periodic

variable [NeZero L]

/-- **The hypercubic torus has `𝒩_links = d L^d` links**, against the `d (L - 1) L^{d-1}` of
open boundary conditions in arXiv:1804.02082, line 587. -/
theorem card_links_hypercubic :
    (Fintype.card ((Fin d → ZMod L) × Fin d) : ℝ) = d * L ^ d := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

/-- **The gauge–matter parts of the source are matchings of the hypercubic torus**: for `L > 2`
even and classes `cls` with the link sets of the source (the links of one direction starting at
even or at odd vertices, arXiv:1804.02082, line 401), every vertex is an end point of at most one
link of each of the `2d` classes, different links have different end points, and three pairwise
meeting links share an end point. -/
theorem isMatchingSplitting_hypercubic (hL : 2 ∣ L) (hL2 : 2 < L)
    {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1) :
    IsMatchingSplitting (fun e ↦ {(hypercubicTorus L d).src e, (hypercubicTorus L d).dst e}) cls :=
  isMatchingSplitting_of_coloring (hypercubicParity hL) (hypercubicParity_src_ne_dst hL)
    (fun _ _ ↦ eq_of_hypercubic_pair_eq hL2) fun _ l l' hl hl' h ↦
      eq_of_hypercubicParity_eq hL hl hl' ((hcls l l').mp h).1 ((hcls l l').mp h).2

variable (hL : 2 ∣ L)
variable [LinearOrder (Fin d → ZMod L)] (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => hypercubicModel (d := d) c hL elec helec lamE lamB lamGM m

include hlamE hm helecH in
/-- **The first-order Trotter error on the hypercubic torus in closed form**: on the periodic
hypercubic lattice `(ℤ_L)^d` with `L > 2` even and the `2d + 3` parts of the Hamiltonian applied
in any order `σ`, `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε + M λ_GM
+ (2d - 1)/2 λ_GM²)` with `𝒩_links = d L^d`. This is `firstordertrott` of arXiv:1804.02082
(lines 567–573) for `d_U = 1`, with the gauge–matter constant `(2d - 1)/2` in place of the printed
`(2d - 1)/4`. -/
theorem norm_exp_sub_trotter_le_hypercubic (hL2 : 2 < L)
    {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1)
    (σ : Equiv.Perm (Fin (2 * d + 3))) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        trotter ((𝕂).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls ∘ σ) t N‖ ≤
      t ^ 2 * (d * L ^ d) / N *
        (4 * (d - 1) * (𝕂).electricNorm * (𝕂).magneticNorm + ‖lamGM‖ * (𝕂).electricNorm +
          ‖m‖ * ‖lamGM‖ + (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [← card_links_hypercubic]
  exact norm_exp_sub_trotter_le_lattice c _ _ helec lamGM (isOrientationReversal_hypercubic G lamB)
    hlamE hm helecH (fun p ↦ card_links_hypercubicPlaquette _ p.2.property)
    (fun e ↦ (card_filter_mem_links_hypercubicPlaquette e).le)
    (isMatchingSplitting_hypercubic hL hL2 hcls) σ t hN

include hlamE hm helecH in
/-- **The second-order Trotter error on the hypercubic torus with the constants of the source**:
on the periodic hypercubic lattice `(ℤ_L)^d` with `L > 2` even and the `2d` gauge–matter parts of
the source (in any order), `N` steps of the symmetric product formula differ from `e^{-iHt}` by at
most `|t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM + 16 (d - 1) β² ε) + 2 ε M λ_GM
+ 2(4d - 1) ε λ_GM² + ε² λ_GM + 4d M λ_GM² + M² λ_GM + (2d - 1)((4d - 1)/3 + 1/2) λ_GM³)` with
`𝒩_links = d L^d`. This is `secondordertrott` of arXiv:1804.02082 (lines 579–586) for `d_U = 1`
with all its coefficients, plus the two triples that the source omits. -/
theorem norm_exp_sub_symmetricTrotter_le_hypercubic (hL2 : 2 < L)
    {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        symmetricTrotter ((𝕂).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls) t N‖ ≤
      |t| ^ 3 * (d * L ^ d) / (6 * N ^ 2) *
        ((d - 1) * (32 * (𝕂).magneticNorm * (𝕂).electricNorm ^ 2 +
            8 * (𝕂).magneticNorm * (𝕂).electricNorm * ‖lamGM‖ +
            16 * (d - 1) * (𝕂).magneticNorm ^ 2 * (𝕂).electricNorm) +
          2 * (𝕂).electricNorm * ‖m‖ * ‖lamGM‖ +
          2 * (4 * d - 1) * (𝕂).electricNorm * ‖lamGM‖ ^ 2 +
          (𝕂).electricNorm ^ 2 * ‖lamGM‖ + 4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hsplit := isMatchingSplitting_hypercubic hL hL2 hcls
  rw [← card_links_hypercubic]
  exact norm_exp_sub_symmetricTrotter_le_lattice c _ _ helec lamGM
    (isOrientationReversal_hypercubic G lamB) hlamE hm helecH
    (fun p ↦ card_links_hypercubicPlaquette _ p.2.property)
    (fun e ↦ (card_filter_mem_links_hypercubicPlaquette e).le) hsplit
    (.inl (hsplit.card_fiber_of_card_star fun v ↦ by
      rw [← card_filter_hypercubic_ends v]
      exact congrArg _ (Finset.filter_congr fun l _ ↦ by simp [eq_comm]))) t hN

include hlamE hm helecH in
/-- **The fourth-order Trotter error on the hypercubic torus**: on the periodic hypercubic lattice
`(ℤ_L)^d` with `L > 2` even and the `2d` gauge–matter parts of arXiv:1804.02082 (in any order), for
`J` at least the norms `ε`, `β`, `|M|` and `|λ_GM|`, `N` steps of Suzuki's formula `𝒮₄` over the
parts differ from `e^{-iHt}` by at most
`(24/5) (7/3)^5 |t|^5/N^4 (2(4d + 2)J)^4 J (d² + d + 1) L^d`: proportional to the volume. From the
bound with nested commutators of arXiv:1912.08854, `theory.tex`, lines 269–290. -/
theorem norm_suzukiFour_sub_exp_le_hypercubic (hL2 : 2 < L)
    {cls : (Fin d → ZMod L) × Fin d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.2 = e'.2 ∧ hypercubicParity hL e.1 = hypercubicParity hL e'.1)
    {J : ℝ} (hJE : (𝕂).electricNorm ≤ J) (hJB : (𝕂).magneticNorm ≤ J) (hJM : ‖m‖ ≤ J)
    (hJGM : ‖lamGM‖ ≤ J) {order : List (Fin (2 * d + 3))} (horder : order.Perm univ.toList)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖productFormula
          (fun k ↦ (-Complex.I) • (𝕂).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls k)
          (suzukiList order 1) (t / N) ^ N -
        NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
      24 / 5 * (7 / 3) ^ 5 * (|t| ^ 5 / N ^ 4) * (2 * ((4 * d + 2) * J)) ^ 4 *
        (J * ((d ^ 2 + d + 1) * L ^ d)) := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine (norm_suzukiFour_sub_exp_le_lattice c _ _ helec lamGM
    (isOrientationReversal_hypercubic G lamB) hlamE hm helecH
    (fun p ↦ card_links_hypercubicPlaquette _ p.2.property)
    (fun e ↦ (card_filter_mem_links_hypercubicPlaquette e).le)
    (isMatchingSplitting_hypercubic hL hL2 hcls) hJE hJB hJM hJGM horder t hN).trans_eq ?_
  rw [card_links_hypercubic, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

end Periodic

/-! ### The open lattice -/

section Open

/-- **The `2d` gauge–matter parts have `𝒩_links/(2d)` links each**, for `d ≥ 2` or `L` odd:
for classes `cls` with the link sets of arXiv:1804.02082 (the links of one direction starting at
even or at odd vertices, line 401), `2d` times the number of links of a class is `𝒩_links`.
This gives the factor `𝒩_links/d` of lines 1120 and 1171. -/
theorem two_mul_mul_card_filter_hypercubicOpenClass (hdL : 2 ≤ d ∨ Odd L)
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.val.2 = e'.val.2 ∧ hypercubicOpenParity e.val.1 = hypercubicOpenParity e'.val.1)
    (k : Fin (2 * d)) :
    2 * d * (univ.filter fun l ↦ cls l = k).card = Fintype.card (HypercubicOpenLink L d) := by
  have hle : ∀ k, 2 * (univ.filter fun l ↦ cls l = k).card ≤ (L - 1) * L ^ (d - 1) := by
    intro k
    by_cases h : ∃ l, cls l = k
    · obtain ⟨l₀, rfl⟩ := h
      rw [← two_mul_card_hypercubicOpenLink_dir_parity hdL l₀.val.2
        (hypercubicOpenParity l₀.val.1)]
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

/-- **The gauge–matter parts of the source are matchings of the open hypercubic lattice**: for
classes `cls` with the link sets of the source (the links of one direction starting at even or at
odd vertices, arXiv:1804.02082, line 401), every vertex is an end point of at most one link of
each of the `2d` classes, different links have different end points, and three pairwise meeting
links share an end point. -/
theorem isMatchingSplitting_hypercubicOpen {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.val.2 = e'.val.2 ∧ hypercubicOpenParity e.val.1 = hypercubicOpenParity e'.val.1) :
    IsMatchingSplitting (fun e ↦ {(hypercubicOpen L d).src e, (hypercubicOpen L d).dst e}) cls :=
  isMatchingSplitting_of_coloring hypercubicOpenParity hypercubicOpenParity_src_ne_dst
    (fun _ _ ↦ eq_of_hypercubicOpen_pair_eq) fun _ l l' hl hl' h ↦
      eq_of_hypercubicOpenParity_eq hl hl' ((hcls l l').mp h).1 ((hcls l l').mp h).2

variable [LinearOrder (Fin d → Fin L)] (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂ₒ" => hypercubicOpenModel (L := L) (d := d) c elec helec lamE lamB lamGM m

include hlamE hm helecH in
/-- **The first-order Trotter error on the open hypercubic lattice in closed form, for every `d`
and `L`**: on `{0, …, L - 1}^d` with open boundary conditions and the `2d + 3` parts of the
Hamiltonian applied in any order `σ`, `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε
+ M λ_GM + (2d - 1)/2 λ_GM²)` with `𝒩_links = d (L - 1) L^{d-1}` (line 587). This is
`firstordertrott` of arXiv:1804.02082 (lines 567–573) for `d_U = 1`, with the gauge–matter
constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`. -/
theorem norm_exp_sub_trotter_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.val.2 = e'.val.2 ∧ hypercubicOpenParity e.val.1 = hypercubicOpenParity e'.val.1)
    (σ : Equiv.Perm (Fin (2 * d + 3))) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        trotter ((𝕂ₒ).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls ∘ σ) t N‖ ≤
      t ^ 2 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / N *
        (4 * (d - 1) * (𝕂ₒ).electricNorm * (𝕂ₒ).magneticNorm + ‖lamGM‖ * (𝕂ₒ).electricNorm +
          ‖m‖ * ‖lamGM‖ + (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  rw [mul_assoc d, ← card_hypercubicOpenLink]
  exact norm_exp_sub_trotter_le_lattice c _ _ helec lamGM
    (isOrientationReversal_hypercubicOpen G lamB) hlamE hm helecH card_links_hypercubicOpenPlaquette
    card_filter_mem_links_hypercubicOpenPlaquette_le (isMatchingSplitting_hypercubicOpen hcls)
    σ t hN

include hlamE hm helecH in
/-- **The second-order Trotter error on the open hypercubic lattice with the constants of the
source, for every `d` and `L`**: on `{0, …, L - 1}^d` with open boundary conditions and the `2d`
gauge–matter parts of the source in any order (line 401), `N` steps of the symmetric product
formula differ from `e^{-iHt}` by at most `|t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM
+ 16 (d - 1) β² ε) + 2 ε M λ_GM + 2(4d - 1) ε λ_GM² + ε² λ_GM + 4d M λ_GM² + M² λ_GM
+ (2d - 1)((4d - 1)/3 + 1/2) λ_GM³)` with `𝒩_links = d (L - 1) L^{d-1}` (line 587). This is
`secondordertrott` of arXiv:1804.02082 (lines 579–586) for `d_U = 1` with all its coefficients,
plus the two triples that the source omits. -/
theorem norm_exp_sub_symmetricTrotter_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.val.2 = e'.val.2 ∧ hypercubicOpenParity e.val.1 = hypercubicOpenParity e'.val.1)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        symmetricTrotter ((𝕂ₒ).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls) t N‖ ≤
      |t| ^ 3 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / (6 * N ^ 2) *
        ((d - 1) * (32 * (𝕂ₒ).magneticNorm * (𝕂ₒ).electricNorm ^ 2 +
            8 * (𝕂ₒ).magneticNorm * (𝕂ₒ).electricNorm * ‖lamGM‖ +
            16 * (d - 1) * (𝕂ₒ).magneticNorm ^ 2 * (𝕂ₒ).electricNorm) +
          2 * (𝕂ₒ).electricNorm * ‖m‖ * ‖lamGM‖ +
          2 * (4 * d - 1) * (𝕂ₒ).electricNorm * ‖lamGM‖ ^ 2 +
          (𝕂ₒ).electricNorm ^ 2 * ‖lamGM‖ + 4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3) := by
  rw [mul_assoc d, ← card_hypercubicOpenLink]
  refine norm_exp_sub_symmetricTrotter_le_lattice c _ _ helec lamGM
    (isOrientationReversal_hypercubicOpen G lamB) hlamE hm helecH card_links_hypercubicOpenPlaquette
    card_filter_mem_links_hypercubicOpenPlaquette_le (isMatchingSplitting_hypercubicOpen hcls)
    ?_ t hN
  by_cases hd : 2 ≤ d
  · exact .inl (two_mul_mul_card_filter_hypercubicOpenClass (.inl hd) hcls)
  · exact .inr (by omega)

end Open

end FiniteGroupFermion

end LGT

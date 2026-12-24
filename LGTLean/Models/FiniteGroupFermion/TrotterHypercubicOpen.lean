/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.HypercubicOpen
import LGTLean.Models.FiniteGroupFermion.LatticeTrotter

/-!
# The Trotter bounds on the open hypercubic lattice in closed form

For the model of `LGTLean.Models.FiniteGroupFermion.HypercubicOpen` on the hypercubic lattice
`{0, …, L - 1}^d` with open boundary conditions, the lattice of arXiv:1804.02082 with
`𝒩_links = d (L - 1) L^{d-1}` links (line 587), and the `2d` gauge–matter parts of the source
(the links of one direction starting at even or at odd vertices, line 401 and `Trott`,
line 560, in any order), the bounds of `LGTLean.Models.FiniteGroupFermion.LatticeTrotter` hold for
every `d` and `L`: every plaquette has four links, every link lies in at most `4(d - 1)` plaquette
terms, and the `2d` classes of links are matchings.

* First order (`LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubicOpen`):
  `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²)`,
  `firstordertrott` (lines 567–573) with `d_U = 1` and the corrected gauge–matter constant
  `(2d - 1)/2` in place of the printed `(2d - 1)/4`.
* Second order (`LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubicOpen`):
  `‖e^{-iHt} - 𝒰_{2,N}(t)‖ ≤ |t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM
  + 16 (d - 1) β² ε) + 2 ε M λ_GM + 2(4d - 1) ε λ_GM² + ε² λ_GM + 4d M λ_GM² + M² λ_GM
  + (2d - 1)((4d - 1)/3 + 1/2) λ_GM³)`, `secondordertrott` (lines 579–586) with `d_U = 1` and
  every printed coefficient, plus the triples `8(d - 1) β ε λ_GM` and `2 ε M λ_GM` that the
  source omits (lines 1157–1164) and which do not vanish.

Here `ε` and `β` are the largest norms of the electric and the magnetic terms
(`λ_E max_j |f(j)|` and `λ_B` in the source), and `M`, `λ_GM` the norms of the mass and of the
coupling. The bracket is that of `LGTLean.Models.FiniteGroupFermion.TrotterHypercubic` on the
torus, with `𝒩_links = d (L - 1) L^{d-1}` in place of `d L^d`.

For `d ≥ 2` or `L` odd the `2d` classes have `𝒩_links/(2d)` links each
(`LGT.FiniteGroupFermion.two_mul_mul_card_filter_hypercubicOpenClass`). The remaining case is
the open chain, `d = 1` with `L` even, where the class of even sources has `L/2` links and that
of odd sources `L/2 - 1`. Counted per bond, with the larger class first, the meeting pairs number
at most `L` and the triples of three bonds at most `3L`, above the per-link form
`𝒩_links = L - 1` and `3(L - 1)`. Counted as pairs, the meeting pairs of bonds in different
classes number at most `𝒩_links (2d - 1)` for any sizes and order of the classes, and for at most
two classes each pair carries at most three triples; on the chain there are `L - 2` pairs and at
most `3(L - 2)` triples. At `d = 1` there are no plaquettes, and the bracket is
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

**Scope restriction (finite groups, one-dimensional representation):** the source states the
bounds for `U(1)` and `SU(2)` on a cubic lattice; here the group is finite and the
representation a character (`d_U = 1`). Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `LGT.FiniteGroupFermion.two_mul_mul_card_filter_hypercubicOpenClass` — for `d ≥ 2` or `L`
  odd, every class has `𝒩_links/(2d)` links.
* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_hypercubicOpen` — the first-order bound.
* `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_hypercubicOpen` — the second-order
  bound.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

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

/-- Two links of one class with a common end point are equal. -/
theorem eq_of_hypercubicOpenClass_eq {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.1.2 = e'.1.2 ∧ hypercubicOpenParity e.1.1 = hypercubicOpenParity e'.1.1)
    (v : Fin d → Fin L) (e e' : HypercubicOpenLink L d)
    (he : (hypercubicOpen L d).src e = v ∨ (hypercubicOpen L d).dst e = v)
    (he' : (hypercubicOpen L d).src e' = v ∨ (hypercubicOpen L d).dst e' = v)
    (h : cls e = cls e') : e = e' :=
  eq_of_hypercubicOpenParity_eq he he' ((hcls e e').mp h).1 ((hcls e e').mp h).2

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (Fin d → Fin L)]

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => hypercubicOpenModel (L := L) (d := d) c elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => hypercubicOpenSystem (L := L) (d := d) c

set_option quotPrecheck false in
/-- The largest norm of an electric term. -/
local notation "ε₀" => ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖

set_option quotPrecheck false in
/-- The largest norm of a magnetic term. -/
local notation "β₀" => ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖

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
(`KogutSusskind.sum_card_meet_lt_le`). -/
theorem norm_exp_sub_trotter_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.1.2 = e'.1.2 ∧ hypercubicOpenParity e.1.1 = hypercubicOpenParity e'.1.1) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.lieEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _).reverse t N‖ ≤
      t ^ 2 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / N *
        (4 * (d - 1) * ε₀ * β₀ + ‖lamGM‖ * ε₀ + ‖m‖ * ‖lamGM‖ +
          (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  refine (norm_exp_sub_trotter_le_card_links c elec helec lamGM hypercubicOpenParity_src_ne_dst
    (fun _ _ ↦ eq_of_hypercubicOpen_pair_eq) (isPlaquetteReversal_hypercubicOpen G lamB) hlamE hm
    helecH (eq_of_hypercubicOpenClass_eq hcls) card_filter_mem_links_hypercubicOpenPlaquette_le t
    hN).trans_eq ?_
  rw [card_links_hypercubicOpen]
  rcases cast_four_mul_sub_one d with hd | hd
  · rw [hd]
    push_cast
    ring
  · simp [hd]

include hlamE hm helecH in
/-- **The second-order Trotter error on the open hypercubic lattice with the constants of the
source, for every `d` and `L`**: on `{0, …, L - 1}^d` with open boundary conditions and the `2d`
gauge–matter parts of the source in any order (line 401), `N` steps of the symmetric product
formula differ from `e^{-iHt}` by at most `|t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM
+ 16 (d - 1) β² ε) + 2 ε M λ_GM + 2(4d - 1) ε λ_GM² + ε² λ_GM + 4d M λ_GM² + M² λ_GM
+ (2d - 1)((4d - 1)/3 + 1/2) λ_GM³)` with `𝒩_links = d (L - 1) L^{d-1}` (line 587). This is
`secondordertrott` of arXiv:1804.02082 (lines 579–586) for `d_U = 1`, with all its
coefficients: `32(d - 1)` of `β ε²` and `16(d - 1)²` of `β² ε` (lines 1159–1160),
`2(2(2d - 1) + 1)` of `ε λ²` and `1` of `ε² λ` (lines 1161–1162), `4d` of `M λ²` and `1` of `M² λ`
(lines 1163–1164), `(2d - 1)((4d - 1)/3 + 1/2)` of `λ³` (lines 1171–1180), plus the two triples
`8(d - 1) β ε λ_GM` and `2 ε M λ_GM` that the source omits. For `d ≤ 1` the classes are
counted by meeting pairs, each carrying at most three triples of three bonds
(`KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le`); for `d ≥ 2` they have
`𝒩_links/(2d)` links each. -/
theorem norm_exp_sub_symmetricTrotter_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.1.2 = e'.1.2 ∧ hypercubicOpenParity e.1.1 = hypercubicOpenParity e'.1.1) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        ProductFormula.strangEvolution ((𝕂).splitting (fun _ ↦ parity ℂ) Prod.fst cls)
          (List.finRange _) t N‖ ≤
      |t| ^ 3 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / (6 * N ^ 2) *
        ((d - 1) * (32 * β₀ * ε₀ ^ 2 + 8 * β₀ * ε₀ * ‖lamGM‖ + 16 * (d - 1) * β₀ ^ 2 * ε₀) +
          2 * ε₀ * ‖m‖ * ‖lamGM‖ + 2 * (4 * d - 1) * ε₀ * ‖lamGM‖ ^ 2 + ε₀ ^ 2 * ‖lamGM‖ +
          4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3) := by
  refine (norm_exp_sub_symmetricTrotter_le_card_links c elec helec lamGM
    hypercubicOpenParity_src_ne_dst (fun _ _ ↦ eq_of_hypercubicOpen_pair_eq)
    (isPlaquetteReversal_hypercubicOpen G lamB) hlamE hm helecH (eq_of_hypercubicOpenClass_eq hcls)
    card_filter_mem_links_hypercubicOpenPlaquette_le card_links_hypercubicOpenPlaquette
    ((le_or_gt 2 d).imp (fun hd ↦ two_mul_mul_card_filter_hypercubicOpenClass (.inl hd) hcls)
      fun hd ↦ by omega) t hN).trans_eq ?_
  rw [card_links_hypercubicOpen]
  rcases cast_four_mul_sub_one d with hd | hd
  · rw [hd]
    push_cast
    ring
  · simp [hd]

end FiniteGroupFermion

end LGT

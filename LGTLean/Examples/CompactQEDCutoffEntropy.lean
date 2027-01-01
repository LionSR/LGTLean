/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDLocalCutoff
import LGTLean.Examples.CompactQEDPlanar
import LGTLean.States.PlanarEntropy

/-!
# Entropy and mutual information of a state of integer fluxes from its approximation with a cutoff

Let `Ω` be a unit vector of `ℓ²` of the integer fluxes of finitely many links. Give every link a
height `M_e`, and let `Φ` be a unit vector supported on the fluxes `|l_e| ≤ M_e` with
`‖Ω - Φ‖ ≤ δ`. If the weight of `Ω` on `|l_e| > M_e + j` for some `e ∈ B` is at most
`((δ / 2) exp (-j / 4))²` for every `j`, then

`|S(Ω_{M'}) - S(Φ)| ≤ 550 √δ (1 + ∑_{e ∈ B} log (2 M_e + 3))` for all heights `M' ≥ M`,

`S` the entropy of the set `B` of links and `Ω_{M'}` the normalized restriction of `Ω` to
`|l_e| ≤ M'_e` (`LGT.CompactQED.abs_regionEntropy_heightState_sub_le`). Nothing on the right depends
on `M'`, on the number of the other links or on their heights. The same holds, with `1100` in place
of `550`, for the mutual information `I(B : J)` of `B` with any set `J` of links disjoint from `B`
(`LGT.CompactQED.abs_regionMutualInformation_heightState_sub_le`). These are the general statements
of `LGTLean/Reduction/BoxEntropy.lean` for the integers.

**Compact QED with a gap**; the gap `Δ` is a hypothesis.

* One height for all links of a finite lattice, of order `log L / log log L`
  (`LGT.CompactQED.exists_abs_regionEntropy_heightState_sub_le`): the error is a power of `1 / L`.
* The heights `⌈log (n + d(e, c))⌉` on the `L × L` square lattice
  (`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le`): for a set `B` of links at distance
  at most `n` from `c`, **the error is at most `n^{-s}`, with constants that do not depend on `L`**,
  for the entropy of `B` and for `I(B : J)` with every `J`; the exponent `s` is arbitrary. This is
  `LGT.LocalCutoff.exists_abs_regionEntropy_posHeight_sub_le`.

In the second case the error is small because the heights near `c` grow with `n`. For heights that
do not grow with the region the argument gives nothing: arXiv:2203.16012 (`TEXT_main.tex`, line 103)
notes that the dependence of Fannes' inequality on the dimension spoils an area law obtained in this
way.

## Main results

* `LGT.CompactQED.abs_regionEntropy_heightState_sub_le` — **the transfer of the entropy**.
* `LGT.CompactQED.abs_regionMutualInformation_heightState_sub_le` — the same for the mutual
  information of `B` with any other set of links; only the links of `B` enter the bound.
* `LGT.CompactQED.exists_abs_regionEntropy_heightState_sub_le`,
  `LGT.CompactQED.exists_abs_regionEntropy_heightState_sub_le_penalized` — one height for all links,
  on the states without static charges, or on all fluxes with a penalty for charges.
* `LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le` — **heights that do not know the
  size of the lattice**.
-/

open LGT.FluxTail LGT.ZNLimit LGT.AbelianFlux LGT.StrongCoupling LGT.PlanarLinks LGT.BoxEntropy
open LGT.LocalCutoff ManyBody Matrix Entropy
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

/-- The fluxes `|l_e| ≤ M_e` of a link, as a finite set of integers. -/
abbrev fluxWindow {ι : Type*} (M : ι → ℕ) (e : ι) : Finset ℤ := Finset.Icc (-(M e : ℤ)) (M e)

/-- The configurations with fluxes `|l_e| ≤ M_e`. -/
abbrev HeightConfig {ι : Type*} (M : ι → ℕ) : Type _ := Config fun e ↦ fluxWindow M e

theorem fluxWindow_mono {ι : Type*} {M M' : ι → ℕ} (hM : ∀ e, M e ≤ M' e) (e : ι) :
    fluxWindow M e ⊆ fluxWindow M' e := by
  have := hM e
  exact Finset.Icc_subset_Icc (by omega) (by omega)

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **The normalized restriction of a vector to the fluxes `|l_e| ≤ M_e`.** -/
abbrev heightState (Ω : ℓ²(E → ℤ, ℂ)) (M : E → ℕ) : EuclideanSpace ℂ (HeightConfig M) :=
  boxState Ω (fluxWindow M)

/-- The constant of the transfer for one power. -/
theorem transferConst_one : transferConst 1 = 137 := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 8 / 9) (by norm_num)).add
    ((hasSum_geometric_of_lt_one (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)
  have h2 : ∑' i : ℕ, ((i : ℝ) + 2) ^ 1 * (8 / 9) ^ i = 90 := by
    refine (HasSum.tsum_eq ?_)
    convert h1 using 1
    · funext i; ring
    · norm_num
  rw [transferConst, h2]
  norm_num

omit [Fintype E] [DecidableEq E] in
/-- The logarithm of the number of fluxes of the links of `B`. -/
theorem sum_log_card_window_le (M M' : E → ℕ) (B : Finset E) (j : ℕ) :
    ∑ e ∈ B, Real.log ((fluxWindow M' e).filter fun l ↦ l.natAbs ≤ M e + j).card ≤
      (∑ e ∈ B, Real.log (2 * M e + 3)) * (1 + j) ^ 1 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ M e := Nat.cast_nonneg _
  have h1 : (((fluxWindow M' e).filter fun l ↦ l.natAbs ≤ M e + j).card : ℝ) ≤
      (2 * M e + 3) * Real.exp j := by
    have h2 : ((fluxWindow M' e).filter fun l ↦ l.natAbs ≤ M e + j) ⊆
        Finset.Icc (-((M e + j : ℕ) : ℤ)) (M e + j : ℕ) := fun l hl ↦ by
      have := (Finset.mem_filter.1 hl).2
      rw [Finset.mem_Icc]
      omega
    have h3 := Finset.card_le_card h2
    rw [Int.card_Icc] at h3
    have h4 : ((fluxWindow M' e).filter fun l ↦ l.natAbs ≤ M e + j).card ≤ 2 * (M e + j) + 1 := by
      omega
    have h5 : (((fluxWindow M' e).filter fun l ↦ l.natAbs ≤ M e + j).card : ℝ) ≤
        2 * (M e + j) + 1 := by exact_mod_cast h4
    nlinarith [Real.add_one_le_exp (j : ℝ)]
  have h6 : 1 ≤ Real.log (2 * M e + 3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  rcases Nat.eq_zero_or_pos ((fluxWindow M' e).filter fun l ↦ l.natAbs ≤ M e + j).card with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · refine (Real.log_le_log (by exact_mod_cast h0) h1).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, pow_one]
    nlinarith

/-- **The transfer of the entropy.** Let `Ω` be a unit vector of `ℓ²` of the integer fluxes, `Φ` a
unit vector on the fluxes `|l_e| ≤ M_e` with `‖Ω - Φ‖ ≤ δ`, and `B` a set of links. Let the weight
of `Ω` outside `|l_e| ≤ M_e` be at most `1/4`, and its weight on the configurations with
`|l_e| > M_e + j` for some `e ∈ B` at most `((δ / 2) exp (-j / 4))²`, for every `j`. For all heights
`M' ≥ M` the entropy on `B` of the normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs from that
of `Φ` by at most `550 √δ (1 + ∑_{e ∈ B} log (2 M_e + 3))`. Neither the heights `M'` nor the links
outside `B` enter the bound. -/
theorem abs_regionEntropy_heightState_sub_le {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : E → ℕ}
    {Φ : EuclideanSpace ℂ (HeightConfig M)} (hΦ : ‖Φ‖ = 1) {δ : ℝ}
    (hd : ‖Ω - boxIncl (heightEmb M) Φ‖ ≤ δ)
    (hhalf : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) (B : Finset E)
    (htail : ∀ j : ℕ, ‖cut {l : E → ℤ | ∃ e ∈ B, ((M e + j : ℕ) : ℤ) < |l e|} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ))) {M' : E → ℕ} (hM' : ∀ e, M e ≤ M' e) :
    |regionEntropy (heightState Ω M') B - regionEntropy Φ B| ≤
      550 * √δ * (1 + ∑ e ∈ B, Real.log (2 * M e + 3)) := by
  have h0 : 0 ≤ ∑ e ∈ B, Real.log (2 * (M e : ℝ) + 3) := Finset.sum_nonneg fun e _ ↦
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (M e) : (0 : ℝ) ≤ _)])
  have h1 := abs_regionEntropy_boxState_sub_le hΩ (s := fluxWindow M) hΦ hd hhalf B
    (f := Int.natAbs) (M := M) (fun e _ l hl ↦ by have := Finset.mem_Icc.1 hl; omega)
    (fun j ↦ by simpa only [Int.abs_eq_natAbs, Nat.cast_lt] using htail j) h0
    (s' := fluxWindow M') (fluxWindow_mono hM') (a := 1) (sum_log_card_window_le M M' B)
  rw [transferConst_one] at h1
  refine h1.trans ?_
  gcongr
  norm_num

/-- **The transfer of the mutual information.** In the situation of
`LGT.CompactQED.abs_regionEntropy_heightState_sub_le`, let `J` be a set of links disjoint from `B`.
The mutual information `I(B : J)` of the normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs
from that of `Φ` by at most `1100 √δ (1 + ∑_{e ∈ B} log (2 M_e + 3))`, for all heights `M' ≥ M`. The
number of links in `J`, their heights and the tails of `Ω` on them do not enter the bound. -/
theorem abs_regionMutualInformation_heightState_sub_le {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1)
    {M : E → ℕ} {Φ : EuclideanSpace ℂ (HeightConfig M)} (hΦ : ‖Φ‖ = 1) {δ : ℝ}
    (hd : ‖Ω - boxIncl (heightEmb M) Φ‖ ≤ δ)
    (hhalf : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) {B J : Finset E} (hBJ : Disjoint B J)
    (htail : ∀ j : ℕ, ‖cut {l : E → ℤ | ∃ e ∈ B, ((M e + j : ℕ) : ℤ) < |l e|} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ))) {M' : E → ℕ} (hM' : ∀ e, M e ≤ M' e) :
    |regionMutualInformation (heightState Ω M') B J - regionMutualInformation Φ B J| ≤
      1100 * √δ * (1 + ∑ e ∈ B, Real.log (2 * M e + 3)) := by
  have h0 : 0 ≤ ∑ e ∈ B, Real.log (2 * (M e : ℝ) + 3) := Finset.sum_nonneg fun e _ ↦
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (M e) : (0 : ℝ) ≤ _)])
  have h1 := abs_regionMutualInformation_boxState_sub_le hΩ (s := fluxWindow M) hΦ hd hhalf hBJ
    (f := Int.natAbs) (M := M) (fun e _ l hl ↦ by have := Finset.mem_Icc.1 hl; omega)
    (fun j ↦ by simpa only [Int.abs_eq_natAbs, Nat.cast_lt] using htail j) h0
    (s' := fluxWindow M') (fluxWindow_mono hM') (a := 1) (sum_log_card_window_le M M' B)
  rw [transferConst_one] at h1
  refine h1.trans ?_
  gcongr
  norm_num

/-! ### Compact QED -/

section CompactQED

variable {V : Type*} [Fintype V] [DecidableEq V] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- **The entropy of an eigenvector of compact QED from an approximation with a cutoff.** Let `Ω` be
a normalized eigenvector whose energy is the least one on all fluxes. Let `Y` and
`M ≥ 4 Y / log Y` be as in `LGT.CompactQED.norm_cut_compl_le_of_le`, with
`√(8|E|) exp (-Y) ≤ δ / 2`, `δ ≤ 1`. If `Φ` is a unit vector on the fluxes `|l_e| ≤ M` with
`‖Ω - Φ‖ ≤ δ`, the entropy of the normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs from that
of `Φ` by at most `550 √δ (1 + |B| log (2 M + 3))`, for all heights `M'_e ≥ M` and every set `B` of
links. -/
theorem abs_regionEntropy_heightState_sub_le_of_eigen (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ : ℝ}
    (hnorm : ‖Ω‖ = 1) (heigen : ∀ l, (hopData Λ plaq g).act Ω l = E₀ * Ω l)
    (hE : (hopData Λ plaq g).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn0 : 0 < n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {δ Y : ℝ} (hδ1 : δ ≤ 1) (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y)
    (hδY : √(8 * Fintype.card E) * Real.exp (-Y) ≤ δ / 2) {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M)
    {Φ : EuclideanSpace ℂ (HeightConfig fun _ : E ↦ M)} (hΦ : ‖Φ‖ = 1)
    (hd : ‖Ω - boxIncl (heightEmb fun _ : E ↦ M) Φ‖ ≤ δ) (B : Finset E) {M' : E → ℕ}
    (hMM' : ∀ e, M ≤ M' e) :
    |regionEntropy (heightState Ω M') B - regionEntropy Φ B| ≤
      550 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  have hY0 : 0 < Y := (Real.exp_pos 1).trans_le hY
  have hl1 : 1 ≤ Real.log Y := by rwa [Real.le_log_iff_exp_le hY0]
  -- the tails: a larger cutoff belongs to a larger `Y`
  have htail : ∀ j : ℕ, ‖cut (Set.range (heightEmb fun _ : E ↦ M + j))ᶜ Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ)) := fun j ↦ by
    have hYj : Y ≤ Y + j / 4 := le_add_of_nonneg_right (by positivity)
    have hMj : 4 * (Y + j / 4) / Real.log (Y + j / 4) ≤ (M + j : ℕ) := by
      have h1 : Real.log Y ≤ Real.log (Y + j / 4) := Real.log_le_log hY0 hYj
      have h2 : 4 * Y / Real.log (Y + j / 4) ≤ 4 * Y / Real.log Y := by gcongr
      have h3 : (j : ℝ) / Real.log (Y + j / 4) ≤ j :=
        div_le_self (by positivity) (hl1.trans h1)
      rw [show 4 * (Y + j / 4) = 4 * Y + j by ring, add_div]
      push_cast
      linarith
    refine (norm_cut_compl_le_of_le hg hnorm heigen hE hflow hn0 hn (hY.trans hYj)
      (hYg.trans hYj) hMj fun l _ hl ↦ mem_range_heightEmb.2 hl).trans ?_
    rw [neg_add, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδY (Real.exp_pos _).le
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  have h0 := htail 0
  rw [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h0
  have hsub (j : ℕ) : {l : E → ℤ | ∃ e ∈ B, ((M + j : ℕ) : ℤ) < |l e|} ⊆
      (Set.range (heightEmb fun _ : E ↦ M + j))ᶜ := by
    rintro l ⟨e, -, he⟩ hl
    exact absurd (mem_range_heightEmb.1 hl e) (not_le.2 he)
  refine (abs_regionEntropy_heightState_sub_le hnorm hΦ hd (h0.trans (by linarith)) B
    (fun j ↦ (norm_cut_le_of_subset (hsub j) Ω).trans (htail j)) hMM').trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem sqrt_mul_exp_neg_le {Δ δ Y : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hYδ : Real.log (2 * √(8 * Fintype.card E) *
      (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) / δ) ≤ Y) :
    √(8 * Fintype.card E) * Real.exp (-Y) ≤ δ / 2 := by
  have h1 := (Real.le_exp_log _).trans (Real.exp_le_exp.2 hYδ)
  rw [div_le_iff₀ hδ] at h1
  have h2 : 2 * √(8 * Fintype.card E) ≤
      2 * √(8 * Fintype.card E) * (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have h3 := mul_le_mul_of_nonneg_right (h2.trans h1) (Real.exp_pos (-Y)).le
  have h4 : Real.exp Y * δ * Real.exp (-Y) = δ := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- **The entropy of a gapped ground state of compact QED from the truncated theory.** Let `Ω` be a
normalized ground state of the untruncated Hamiltonian among the states without static charges, with
a gap `Δ > 0` among these states, at any coupling `g ≠ 0`, on a finite lattice with at most `n`
plaquettes at a link, each passing it at most once. Let `0 < δ ≤ 1`, let `Y` be at least `e`,
`64 n² / g⁸` and `log (2 √(8|E|) (1 + 2|P| / (g² Δ)) / δ)`, and `M ≥ 4 Y / log Y`. The ground state
`Φ` of the Hamiltonian cut to `|l_e| ≤ M`, on the states without static charges, is unique and has a
gap of at least `Δ / 2`. For every set `B` of links and all heights `M'_e ≥ M` the entropy of the
normalized restriction of `Ω` to `|l_e| ≤ M'_e` differs from the entropy of `Φ` by at most
`550 √δ (1 + |B| log (2 M + 3))`. -/
theorem exists_abs_regionEntropy_heightState_sub_le (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ Δ : ℝ}
    (hΔ : 0 < Δ) (h : (hopData Λ plaq g).IsGappedGroundStateOn (fluxSector Λ 0) Ω E₀ Δ)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ} (hn0 : 0 < n)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {δ Y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y)
    (hYδ : Real.log (2 * √(8 * Fintype.card E) * (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) / δ) ≤ Y)
    {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ _), ‖Φ‖ = 1 ∧
      IsGapped (neutralMatrix Λ plaq g M) E₁ (Δ / 2) ∧
      groundSpace (neutralMatrix Λ plaq g M) E₁ = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl (neutralEmb Λ M) Φ‖ ≤ δ ∧
      ∀ (B : Finset E) (M' : E → ℕ), (∀ e, M ≤ M' e) →
        |regionEntropy (heightState Ω M') B -
            regionEntropy (boxRestr (heightEmb fun _ : E ↦ M) (boxIncl (neutralEmb Λ M) Φ)) B| ≤
          550 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  obtain ⟨E₁, Φ, -, hΦ, hgap, hspan, hd⟩ :=
    exists_isGapped_neutralMatrix hg hΔ h hflow hn0 hn hδ hδ1 hY hYg hYδ hM
  refine ⟨E₁, Φ, hΦ, hgap, hspan, hd, fun B M' hMM' ↦ ?_⟩
  -- the truncated ground state on the window
  have hincl : boxIncl (heightEmb fun _ : E ↦ M)
      (boxRestr (heightEmb fun _ : E ↦ M) (boxIncl (neutralEmb Λ M) Φ)) =
        boxIncl (neutralEmb Λ M) Φ := by
    rw [boxIncl_boxRestr]
    refine lp.ext <| funext fun l ↦ ?_
    by_cases hl : l ∈ Set.range (heightEmb fun _ : E ↦ M)
    · rw [cut_apply_of_mem hl]
    · rw [cut_apply_of_notMem hl, boxIncl_apply_of_notMem]
      exact fun h' ↦ hl (mem_range_heightEmb.2 (mem_range_neutralEmb.1 h').2)
  refine abs_regionEntropy_heightState_sub_le_of_eigen hg h.norm_eq_one h.eigen
    (isLowerBound_of_isGappedGroundStateOn hg hΔ h) hflow hn0 hn hδ1 hY hYg
    (sqrt_mul_exp_neg_le hΔ hδ hYδ) hM ?_ (by rwa [hincl]) B hMM'
  rw [← (boxIncl (heightEmb fun _ : E ↦ M)).norm_map, hincl, LinearIsometry.norm_map, hΦ]

/-- **The same with a penalty for static charges, on all fluxes `|l_e| ≤ M`**, that is on the tensor
product of the spaces of the links. The assumptions on `Ω`, `δ`, `Y` and `M` are those of
`LGT.CompactQED.exists_abs_regionEntropy_heightState_sub_le`, and the penalty
`λ ∑_v (1 - cos (2π ρ_v / K))` is as in `LGT.CompactQED.isGappedGroundState_penalized`. So a bound
`S(Φ) ≤ c` of the entropy of the truncated ground state on a set `B` of links gives
`S ≤ c + 550 √δ (1 + |B| log (2 M + 3))` for the restriction of `Ω` to any larger
heights. -/
theorem exists_abs_regionEntropy_heightState_sub_le_penalized (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)}
    {E₀ Δ lam : ℝ} (hΔ : 0 < Δ)
    (h : (hopData Λ plaq g).IsGappedGroundStateOn (fluxSector Λ 0) Ω E₀ Δ) (hlam : 0 ≤ lam)
    {D K : ℕ} (hD0 : 0 < D) (hK0 : 0 < K)
    (hD : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v).card +
      (Finset.univ.filter fun e ↦ Λ.dst e = v).card ≤ D)
    (hK : D * Δ ≤ g ^ 2 / 2 * (2 * K - D)) (hlamK : Δ ≤ lam * (1 - Real.cos (2 * Real.pi / K)))
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ} (hn0 : 0 < n)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {δ Y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y)
    (hYδ : Real.log (2 * √(8 * Fintype.card E) * (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) / δ) ≤ Y)
    {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (HeightConfig fun _ : E ↦ M)), ‖Φ‖ = 1 ∧
      IsGapped (boxMatrix (heightEmb fun _ : E ↦ M) (penalized Λ plaq g lam K).diag
        (hoppingPart (penalized Λ plaq g lam K))) E₁ (Δ / 2) ∧
      groundSpace (boxMatrix (heightEmb fun _ : E ↦ M) (penalized Λ plaq g lam K).diag
        (hoppingPart (penalized Λ plaq g lam K))) E₁ = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl (heightEmb fun _ : E ↦ M) Φ‖ ≤ δ ∧
      ∀ (B : Finset E) (M' : E → ℕ), (∀ e, M ≤ M' e) →
        |regionEntropy (heightState Ω M') B - regionEntropy Φ B| ≤
          550 * √δ * (1 + B.card * Real.log (2 * M + 3)) := by
  have hE := isLowerBound_of_isGappedGroundStateOn hg hΔ h
  have hpen := isGappedGroundState_penalized hg hΔ h hlam hD0 hK0 hD hK hlamK
  obtain ⟨E₁, Φ, -, hΦ, hgap, hspan, hd⟩ := exists_isGapped_boxMatrix_of_le hg hΔ
    (𝓗 := penalized Λ plaq g lam K) rfl hpen h.eigen hE hflow hn0 hn hδ hδ1 hY hYg hYδ hM
    (heightEmb fun _ : E ↦ M) fun l _ hl ↦ mem_range_heightEmb.2 hl
  exact ⟨E₁, Φ, hΦ, hgap, hspan, hd, fun B M' hMM' ↦
    abs_regionEntropy_heightState_sub_le_of_eigen hg h.norm_eq_one h.eigen hE hflow hn0 hn hδ1 hY
      hYg (sqrt_mul_exp_neg_le hΔ hδ hYδ) hM hΦ hd B hMM'⟩

end CompactQED

/-! ### Heights that do not know the size of the lattice -/

/-- **The entropy near a point, with constants that do not depend on the size of the lattice.** For
every coupling `g ≠ 0` and every `Δ > 0` there is a penalty `λ ≥ 0`, `k` for static charges, and for
every power `s` a number `n₀`, with the following property. Let `Ω` be a normalized ground state
of the untruncated Hamiltonian of compact QED on the `L × L` square lattice, for any `L ≥ 1`, among
the states without static charges, with a gap `Δ` among these states. Let `c` be a point, `n ≥ n₀`
and `M_e = ⌈log (n + d(e, c))⌉`. The Hamiltonian with the penalty and with the fluxes cut off at
`M_e` has a unique ground state `Φ`, with a gap of at least `Δ / 2`, and `‖Ω - Φ‖ ≤ n^{-s}`. For
every set `B` of links at distance at most `n` from `c`, and for all finite sets `s'` of fluxes that
contain `|l_e| ≤ M_e`, the entropy on `B` of the normalized restriction of `Ω` to `s'` differs from
the entropy on `B` of `Φ` by at most `n^{-s}`.

The same holds for the mutual information `I(B : J)`, `J` any set of links disjoint from `B`, of any
size and at any distance. This is `LGT.LocalCutoff.exists_abs_regionEntropy_posHeight_sub_le` for
compact QED. -/
theorem exists_abs_regionEntropy_logHeight_sub_le {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ), ∀ s : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ L : ℕ, 0 < L → ∀ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ c : ℤ × ℤ, ∃ (E : ℝ) (Φ : EuclideanSpace ℂ (Config fun e : Link L ↦
            states Int.natAbs (posHeight linkPos n c e))), ‖Φ‖ = 1 ∧
          IsGapped (boxMatrix (boxConfig fun e : Link L ↦
            states Int.natAbs (posHeight linkPos n c e)) (fun l ↦ ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2)
              (∑ p, planarTerm L g hlam k p)) E (Δ / 2) ∧
          groundSpace (boxMatrix (boxConfig fun e : Link L ↦
            states Int.natAbs (posHeight linkPos n c e)) (fun l ↦ ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2)
              (∑ p, planarTerm L g hlam k p)) E = Submodule.span ℂ {Φ} ∧
          ‖Ω - boxIncl (boxConfig fun e : Link L ↦
            states Int.natAbs (posHeight linkPos n c e)) Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ ∧
          ∀ B : Finset (Link L), (∀ e ∈ B, supDist (linkPos e).val c ≤ n) →
            ∀ s' : Link L → Finset ℤ, (∀ e, states Int.natAbs (posHeight linkPos n c e) ⊆ s' e) →
              |regionEntropy (boxState Ω s') B - regionEntropy Φ B| ≤ ((n : ℝ) ^ s)⁻¹ ∧
              ∀ J : Finset (Link L), Disjoint B J →
                |regionMutualInformation (boxState Ω s') B J - regionMutualInformation Φ B J| ≤
                  ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨lam, hlam, k, H⟩ := exists_isGappedGroundState_planarTerm hg hΔ
  refine ⟨lam, hlam, k, fun s ↦ ?_⟩
  obtain ⟨n₀, h⟩ := exists_abs_regionEntropy_posHeight_sub_le (planarBounds hg hlam) hΔ s
  exact ⟨n₀, fun n hn L hL Ω E₀ hsec c ↦ h n hn ⟨((⟨0, hL⟩, ⟨0, hL⟩), 0)⟩
    (isPlanarHamiltonian_planarTerm hg hlam k) (H L Ω E₀ hsec) c⟩

end CompactQED

end LGT

end

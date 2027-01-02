/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.TorusTransport

/-!
# Local indistinguishability along a path of gapped Hamiltonians on a torus: exponential accuracy

Let `H(t)`, `0 ≤ t ≤ 1`, be a Lipschitz path of sums of local terms on the links of the `L × L`
torus, with a space `W(t)` of low eigenvectors whose energies lie in an interval of exponentially
small length, and a gap `Δ` above it, uniformly in `t` and `L` (`LGT.IsTorusPath`). Suppose that
at `t = 0` all unit vectors of `W(0)` have the same means for the operators on a set `Y` of links,
and let the links of `X` have distance at least `L/K` from the complement of `Y`. Then there is
`c > 0`, depending only on `K`, `Δ` and the bound `B` of the terms, such that for all sufficiently
large `L` the means of every Hermitian contraction on `X` differ by at most `2 e^{-cL}` between
unit vectors of `W(1)`.

The constants do not depend on the dimension of `W(t)`. By `LGT.IsTorusPath.coarse_erasure` the
spectral flow gives the statement with a fixed error. From a fixed error on a region one obtains
an exponentially small error on a smaller one by using the Hamiltonian `H(1)` alone
(`LGT.IsGappedVacua.distinguishability_le_of_buffer`).

## Main results

* `LGT.eventually_exponential_erasure`: the statement above.
-/

open Matrix ManyBody Finset Filter Topology
open LGT.AbelianDuality (TorusLink)
open LGT.AbelianFields (exists_distance_of_centres)
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-- For `b < a` and `d > 0`, `C n^p e^{-an} ≤ d e^{-bn}` for all large `n`. -/
theorem eventually_scaled_exp_le (C : ℝ) (p : ℕ) {a b d : ℝ} (hab : b < a) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ p * Real.exp (-(a * n)) ≤ d * Real.exp (-(b * n)) := by
  have h := (tendsto_nat_pow_mul_exp_neg p (sub_pos.mpr hab)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hd)] with n hn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_of_lt hn)
    (Real.exp_pos (-(b * n))).le)
  rw [← mul_assoc C, mul_assoc (C * _), ← Real.exp_add,
    show -((a - b) * n) + -(b * (n : ℝ)) = -(a * n) by ring]

/-- For `t, Δ > 0` the sum of the three error terms, due to propagation, to the width of the low
energy space and to the finite time `tL`, divided by `√(1/2)`, is at most `e^{-cL}` for some `c > 0`
and all large `L`. -/
theorem eventually_erasure_estimate {t Δ : ℝ} (ht : 0 < t) (hΔ : 0 < Δ) (B : ℝ) :
    ∃ c > 0, ∀ᶠ L : ℕ in atTop,
      (2 * (2 * (L : ℝ) ^ 2 * B) * (2 * L ^ 2) * Real.exp (-(t * L)) * (t * L) +
        2 * (t * L) * Real.exp (-(Δ * L)) + 3 * Real.exp (-((t * L) * Δ) / 2)) /
        Real.sqrt (1 - 1 / 2) ≤ Real.exp (-(c * L)) := by
  let c := min t (min Δ (t * Δ / 2)) / 2
  have hc : 0 < c := by unfold c; positivity
  have h₁ : c < t := by unfold c; linarith [min_le_left t (min Δ (t * Δ / 2))]
  have h₂ : c < Δ := by
    unfold c
    linarith [(min_le_right t (min Δ (t * Δ / 2))).trans (min_le_left _ _)]
  have h₃ : c < t * Δ / 2 := by
    unfold c
    linarith [(min_le_right t (min Δ (t * Δ / 2))).trans (min_le_right _ _), mul_pos ht hΔ]
  have hden : 0 < Real.sqrt (1 - 1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have he := div_pos hden (show (0 : ℝ) < 3 by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_scaled_exp_le (8 * B * t) 5 h₁ he,
    eventually_scaled_exp_le (2 * t) 1 h₂ he, eventually_scaled_exp_le 3 0 h₃ he]
    with L ha hb hd
  rw [div_le_iff₀ hden, show -((t * L) * Δ) / 2 = -(t * Δ / 2 * L) by ring]
  linarith only [ha, hb, hd]

private theorem eventually_time_radius {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : 0 < v) :
    ∃ t > 0, ∀ᶠ L : ℕ in atTop, ∃ r : ℕ, 1 ≤ r ∧ 8 * K * r ≤ L ∧
      2 * Real.exp 1 * v * (t * L) - r ≤ -(t * L) := by
  let t := (16 * (K : ℝ) * (2 * Real.exp 1 * v + 1))⁻¹
  refine ⟨t, by unfold t; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (8 * K)] with L hL
  let r := L / (8 * K)
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (by positivity : 0 < 8 * K)).mpr (by simpa)
  have hm : L < 8 * K * (r + 1) := Nat.lt_mul_div_succ _ (by positivity)
  have hl : (L : ℝ) ≤ 16 * K * r := by
    exact_mod_cast hm.le.trans (by nlinarith [Nat.mul_le_mul_left (8 * K) hr] :
      8 * K * (r + 1) ≤ 16 * K * r)
  refine ⟨r, hr, Nat.mul_div_le _ _, ?_⟩
  have h : (2 * Real.exp 1 * v + 1) * (t * L) = (L : ℝ) / (16 * K) := by
    unfold t
    field_simp
  have := (div_le_iff₀ (by positivity : 0 < 16 * (K : ℝ))).mpr
    (by simpa only [mul_comm (r : ℝ)] using hl : (L : ℝ) ≤ (r : ℝ) * (16 * K))
  linarith

private theorem exists_intermediate {L K r : ℕ} [NeZero L] (hr : 8 * K * r ≤ L)
    {X Y : Finset (TorusLink L L)}
    (hxy : ∀ i ∈ X, ∀ j ∉ Y, L ≤ K * AbelianDuality.torusDist i.1 j.1) :
    ∃ Z : Finset (TorusLink L L),
      (∀ i ∈ X, ∀ j ∉ Z, 2 * 2 * r < AbelianDuality.torusDist i.1 j.1) ∧
      (∀ i ∈ Z, ∀ j ∉ Y, L ≤ 2 * K * AbelianDuality.torusDist i.1 j.1) := by
  let Z := X.biUnion (linkBall (4 * r))
  refine ⟨Z, ?_, ?_⟩
  · intro i hi j hj
    by_contra! h
    exact hj (mem_biUnion.mpr ⟨i, hi, mem_linkBall.mpr h⟩)
  intro i hi j hj
  obtain ⟨x, hx, hx'⟩ := mem_biUnion.mp hi
  have hb := (AbelianDuality.torusDist_triangle x.1 i.1 j.1).trans
    (Nat.add_le_add_right (mem_linkBall.mp hx') _)
  have := (hxy x hx j hj).trans (Nat.mul_le_mul_left K hb)
  linarith

/-- **Exponential local indistinguishability along a gapped path.** For `K ≥ 1`, `B, Δ > 0` there
is `c > 0` such that for all large `L`: for every path with `IsTorusPath` whose low energies have
exponentially small spread, if the unit vectors of the low energy space at `t = 0` have equal
means for all operators on `Y`, and the links of `X` have distance at least `L/K` from the
complement of `Y`, then the means of every Hermitian contraction on `X` differ by at most
`2 e^{-cL}` between unit vectors of the low energy space at `t = 1`. The constant is uniform in
the Hamiltonians, the number of vectors and the regions. -/
theorem eventually_exponential_erasure {K : ℕ} (hK : 0 < K) {B Δ : ℝ} (hB : 0 < B)
    (hΔ : 0 < Δ) :
    ∃ c > 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] {J : Type*} [Nonempty J]
      {σ : TorusLink L L → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
      {h : ℝ → TorusLink L L → Matrix (Config σ) (Config σ) ℂ}
      {w : ℝ → J → EuclideanSpace ℂ (Config σ)} {E : ℝ → ℝ}
      {X Y : Finset (TorusLink L L)},
      IsTorusPath h w E B (Real.exp (-(Δ * L))) Δ →
      (∀ i ∈ X, ∀ j ∉ Y, L ≤ K * AbelianDuality.torusDist i.1 j.1) →
      HasDistinguishabilityLE (Submodule.span ℂ (Set.range (w 0))) (supportedOperators σ Y) 0 →
      HasDistinguishabilityLE (Submodule.span ℂ (Set.range (w 1))) (supportedOperators σ X)
        (Real.exp (-(c * L))) := by
  obtain ⟨t, ht, htime⟩ := eventually_time_radius hK (show 0 < 162 * B by positivity)
  obtain ⟨c, hc, hfinal⟩ := eventually_erasure_estimate ht hΔ B
  have hsmall : ∀ᶠ L : ℕ in atTop, Real.exp (-(Δ * L)) ≤ Δ / 4 := by
    filter_upwards [(tendsto_nat_pow_mul_exp_neg 0 hΔ).eventually
      (gt_mem_nhds (show 0 < Δ / 4 by positivity))] with L hL
    simpa using le_of_lt hL
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_torusScales (2 * K) B hΔ, htime, hfinal, hsmall] with
    L ha hT hbound hδ
  intro _ J _ σ _ _ h w E X Y P hxy hY
  obtain ⟨a⟩ := ha
  obtain ⟨r, hr, hrL, hspeed⟩ := hT
  obtain ⟨Z, hxz, hzy⟩ := exists_intermediate hrL hxy
  have hweak := P.coarse_erasure hΔ hδ a hzy hY
  obtain ⟨d, hv, hx, hz⟩ := exists_distance_of_centres (S := linkBall 2)
    (show 0 < (2 : ℕ) by decide) (fun _ _ h' ↦ mem_linkBall.mp h') hxz
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hL : 0 < L := NeZero.pos _
  have hsum : ∑ i, ‖h 1 i‖ ≤ 2 * (L : ℝ) ^ 2 * B := by
    refine (sum_le_sum (fun i _ ↦ (P.local_terms 1 h1 i).2.2)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, card_torus_links]
  have hb := (P.band 1 h1).distinguishability_le_of_buffer
    (by positivity) (by linarith) (S := linkBall 2)
    (fun i ↦ (P.local_terms 1 h1 i).2.1) (fun i ↦ (P.local_terms 1 h1 i).1)
    (by positivity) (P.near_le h1) hv hx hr hz (show 0 < t * (L : ℝ) by positivity)
    (by norm_num : (1 : ℝ) / 2 < 1) hweak
  apply hb.mono
  apply le_trans _ hbound
  rw [card_torus_links]
  gcongr

end LGT

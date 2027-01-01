/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Sequences

/-!
# The lowest energy has no corner where the gap is uniform

Let `T_t = T + t V` be symmetric operators with lowest energies `E(t)`, and let `Ω_t` be a unit
eigenvector for `E(t)`, with a gap `Δ` above it for every `t` of an interval.

* `LGT.GapCurvature.le_inner_of_gap`: **a lower bound of the energy at a neighbouring coupling**.
  With `v = ⟨Ω, V Ω⟩`, and if `⟨(V - v)Ω, (T - E) (V - v)Ω⟩ ≤ D`, then
  `E(t + s) ≥ E(t) + s v - 2 (D / Δ²) s²` for all small `s`.
* `LGT.GapCurvature.slope_sub_le`: such bounds for small `s` give
  `v(t) - v(u) ≤ 2 κ (u - t)` for all `t ≤ u`: how small `s` has to be does not enter.
* `LGT.GapCurvature.exists_hasDerivAt`: **if `κ` is uniform along a sequence of functions that
  converges pointwise, the limit is differentiable.**

For a sum of `N` local terms `D` is of the order `N`, by a double commutator
(`LGT.GapCurvature.inner_sub_mean_le`), while the size of `V`, on which the word small depends, is
also of the order `N`. So the energy per site of a family with a uniform gap is differentiable in
the limit of infinite volume: it has no corner.

*Proof of the first bound.* Write a vector as `c Ω + g` with `g ⊥ Ω` and complete the square. No
derivatives of eigenvalues or eigenvectors are used.

These lemmas mention no gauge theory and belong in QICLean.
-/

open Finset Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.GapCurvature

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The energy at a neighbouring coupling is bounded from below** by the tangent and a
parabola. -/
theorem le_inner_of_gap {T V : H →ₗ[ℂ] H} (hT : T.IsSymmetric) (hV : V.IsSymmetric) {Ω : H}
    (hΩ : ‖Ω‖ = 1) {E v Δ D M s : ℝ} (hΔ : 0 < Δ) (hE : T Ω = (E : ℂ) • Ω)
    (hgap : ∀ g, ⟪Ω, g⟫_ℂ = 0 → (E + Δ) * ‖g‖ ^ 2 ≤ RCLike.re ⟪g, T g⟫_ℂ)
    (hv : ⟪Ω, V Ω⟫_ℂ = v)
    (hD : RCLike.re ⟪V Ω - (v : ℂ) • Ω, T (V Ω - (v : ℂ) • Ω)⟫_ℂ -
      E * ‖V Ω - (v : ℂ) • Ω‖ ^ 2 ≤ D)
    (hM : ∀ g, |RCLike.re ⟪g, V g⟫_ℂ - v * ‖g‖ ^ 2| ≤ M * ‖g‖ ^ 2) (hs : 2 * M * |s| ≤ Δ) (f : H) :
    (E + s * v - 2 * (D / Δ ^ 2) * s ^ 2) * ‖f‖ ^ 2 ≤
      RCLike.re ⟪f, T f⟫_ℂ + s * RCLike.re ⟪f, V f⟫_ℂ := by
  set w := V Ω - (v : ℂ) • Ω with hw
  have hΩΩ : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hΩw : ⟪Ω, w⟫_ℂ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, hv, hΩΩ, mul_one, sub_self]
  -- the variance
  have hσ : Δ * ‖w‖ ^ 2 ≤ D := by
    have := hgap w hΩw
    linarith
  set c := ⟪Ω, f⟫_ℂ with hc
  set g := f - c • Ω with hg
  have hf : f = c • Ω + g := by rw [hg]; abel
  have hΩg : ⟪Ω, g⟫_ℂ = 0 := by
    rw [hg, inner_sub_right, inner_smul_right, hΩΩ, mul_one, ← hc, sub_self]
  have hgΩ : ⟪g, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, hΩg, map_zero]
  have hn : ‖f‖ ^ 2 = ‖c‖ ^ 2 + ‖g‖ ^ 2 := by
    have h1 : ⟪c • Ω, g⟫_ℂ = 0 := by rw [inner_smul_left, hΩg, mul_zero]
    have h2 := norm_add_sq (𝕜 := ℂ) (c • Ω) g
    rw [h1, ← hf, norm_smul, hΩ, mul_one] at h2
    simpa using h2
  have hTf : RCLike.re ⟪f, T f⟫_ℂ = E * ‖c‖ ^ 2 + RCLike.re ⟪g, T g⟫_ℂ := by
    have h1 : ⟪Ω, T g⟫_ℂ = 0 := by
      rw [← hT, hE, inner_smul_left, hΩg, mul_zero]
    have h2 : ⟪c • Ω, (c * (E : ℂ)) • Ω⟫_ℂ = ((E * ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_left, inner_smul_right, hΩΩ, mul_one, ← mul_assoc, mul_comm (starRingEnd ℂ c),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [hf, map_add, map_smul, hE, smul_smul, inner_add_left, inner_add_right, inner_add_right, h2,
      inner_smul_left, h1, mul_zero, inner_smul_right, hgΩ, mul_zero, zero_add, add_zero, map_add]
    congr 1
  have hVf : RCLike.re ⟪f, V f⟫_ℂ =
      v * ‖c‖ ^ 2 + 2 * RCLike.re (starRingEnd ℂ c * ⟪w, g⟫_ℂ) + RCLike.re ⟪g, V g⟫_ℂ := by
    have h0 : ⟪V Ω, g⟫_ℂ = ⟪w, g⟫_ℂ := by
      rw [hw, inner_sub_left, inner_smul_left, hΩg, mul_zero, sub_zero]
    have h1 : ⟪c • Ω, V g⟫_ℂ = starRingEnd ℂ c * ⟪w, g⟫_ℂ := by
      rw [inner_smul_left, ← hV, h0]
    have h2 : ⟪g, V (c • Ω)⟫_ℂ = starRingEnd ℂ (starRingEnd ℂ c * ⟪w, g⟫_ℂ) := by
      rw [← hV, ← h1, inner_conj_symm, hV]
    have h3 : ⟪c • Ω, V (c • Ω)⟫_ℂ = ((v * ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_smul, inner_smul_left, inner_smul_right, hv, ← mul_assoc,
        mul_comm (starRingEnd ℂ c), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [hf, map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2, h3]
    simp only [map_add, RCLike.conj_re]
    have h4 : RCLike.re ((v * ‖c‖ ^ 2 : ℝ) : ℂ) = v * ‖c‖ ^ 2 := Complex.ofReal_re _
    rw [h4]
    ring
  have hy : |RCLike.re (starRingEnd ℂ c * ⟪w, g⟫_ℂ)| ≤ ‖c‖ * (‖w‖ * ‖g‖) := by
    refine (RCLike.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  have hG := hgap g hΩg
  have hMg := hM g
  rw [hTf, hVf, hn]
  revert hy hG hMg
  generalize RCLike.re (starRingEnd ℂ c * ⟪w, g⟫_ℂ) = y
  generalize RCLike.re ⟪g, T g⟫_ℂ = t
  generalize RCLike.re ⟪g, V g⟫_ℂ = u
  intro hy hG hMg
  have a1 : -(|s| * (‖c‖ * (‖w‖ * ‖g‖))) ≤ s * y := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  have a2 : -(Δ / 2 * ‖g‖ ^ 2) ≤ s * (u - v * ‖g‖ ^ 2) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul]
    refine neg_le_neg ((mul_le_mul_of_nonneg_left hMg (abs_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have a3 : 2 * (‖w‖ ^ 2 / Δ) * s ^ 2 * ‖c‖ ^ 2 ≤
      2 * (D / Δ ^ 2) * s ^ 2 * (‖c‖ ^ 2 + ‖g‖ ^ 2) := by
    have h1 : ‖w‖ ^ 2 / Δ ≤ D / Δ ^ 2 := by
      rw [div_le_div_iff₀ hΔ (by positivity)]
      nlinarith
    have h2 : 0 ≤ ‖w‖ ^ 2 / Δ := by positivity
    have h3 : 0 ≤ D / Δ ^ 2 := h2.trans h1
    have h4 : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
    gcongr
    linarith
  have a4 : 0 ≤ Δ / 2 * ‖g‖ ^ 2 - 2 * (|s| * (‖c‖ * (‖w‖ * ‖g‖))) +
      2 * (‖w‖ ^ 2 / Δ) * s ^ 2 * ‖c‖ ^ 2 := by
    have h1 : Δ / 2 * ‖g‖ ^ 2 - 2 * (|s| * (‖c‖ * (‖w‖ * ‖g‖))) +
        2 * (‖w‖ ^ 2 / Δ) * s ^ 2 * ‖c‖ ^ 2 =
          Δ / 2 * (‖g‖ - 2 * |s| * ‖c‖ * ‖w‖ / Δ) ^ 2 := by
      rw [← sq_abs s]
      field_simp
      ring
    rw [h1]
    positivity
  linarith

/-- **The double commutator.** For `T = Σ_i h_i` with an eigenvector `Ω`, and if `V` is for each `i`
a sum `W_i + R_i` such that `R_i` commutes with `h_i` and `W_i`, then only the `W_i` enter. -/
theorem inner_sub_mean_le {ι : Type*} [Fintype ι] {T V : H →ₗ[ℂ] H} {h W R : ι → H →ₗ[ℂ] H}
    (hT : T = ∑ i, h i) (hh : ∀ i, (h i).IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ i, (R i).IsSymmetric) (hWR : ∀ i, V = W i + R i)
    (c1 : ∀ i x, R i (h i x) = h i (R i x)) (c2 : ∀ i x, R i (W i x) = W i (R i x))
    {η ω : ι → ℝ} (hη : ∀ i x, ‖h i x‖ ≤ η i * ‖x‖) (hω : ∀ i x, ‖W i x‖ ≤ ω i * ‖x‖)
    (hω0 : ∀ i, 0 ≤ ω i) {Ω : H} (hΩ : ‖Ω‖ = 1) {E v : ℝ} (hE : T Ω = (E : ℂ) • Ω) :
    RCLike.re ⟪V Ω - (v : ℂ) • Ω, T (V Ω - (v : ℂ) • Ω)⟫_ℂ -
      E * ‖V Ω - (v : ℂ) • Ω‖ ^ 2 ≤ ∑ i, 2 * η i * ω i ^ 2 := by
  have hTs : T.IsSymmetric := hT ▸ LinearMap.isSymmetric_sum _ fun i _ ↦ hh i
  have hsw : ∀ x y : H, RCLike.re ⟪x, y⟫_ℂ = RCLike.re ⟪y, x⟫_ℂ := fun x y ↦ by
    rw [← inner_conj_symm, RCLike.conj_re]
  -- the constant `v` drops out
  have h1 : RCLike.re ⟪V Ω - (v : ℂ) • Ω, T (V Ω - (v : ℂ) • Ω)⟫_ℂ -
      E * ‖V Ω - (v : ℂ) • Ω‖ ^ 2 =
        RCLike.re ⟪V Ω, T (V Ω)⟫_ℂ - RCLike.re ⟪V (V Ω), T Ω⟫_ℂ := by
    have e1 : ⟪V Ω, T Ω⟫_ℂ = (E : ℂ) * ⟪V Ω, Ω⟫_ℂ := by rw [hE, inner_smul_right]
    have e2 : ⟪Ω, T (V Ω)⟫_ℂ = (E : ℂ) * ⟪Ω, V Ω⟫_ℂ := by
      rw [← hTs, hE, inner_smul_left, Complex.conj_ofReal]
    have e3 : ⟪Ω, T Ω⟫_ℂ = (E : ℂ) * ⟪Ω, Ω⟫_ℂ := by rw [hE, inner_smul_right]
    have e4 : ⟪V (V Ω), T Ω⟫_ℂ = (E : ℂ) * ⟪V Ω, V Ω⟫_ℂ := by
      rw [hE, inner_smul_right, hV]
    have e5 : ((‖V Ω - (v : ℂ) • Ω‖ ^ 2 : ℝ) : ℂ) =
        ⟪V Ω - (v : ℂ) • Ω, V Ω - (v : ℂ) • Ω⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have e6 : E * ‖V Ω - (v : ℂ) • Ω‖ ^ 2 =
        RCLike.re ((E : ℂ) * ⟪V Ω - (v : ℂ) • Ω, V Ω - (v : ℂ) • Ω⟫_ℂ) := by
      rw [← e5, ← Complex.ofReal_mul]
      exact (Complex.ofReal_re _).symm
    rw [e6, ← map_sub, ← map_sub]
    congr 1
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, e1, e2, e3, e4, Complex.conj_ofReal]
    ring
  have h2 : RCLike.re ⟪V Ω, T (V Ω)⟫_ℂ - RCLike.re ⟪V (V Ω), T Ω⟫_ℂ =
      ∑ i, (RCLike.re ⟪V Ω, h i (V Ω)⟫_ℂ - RCLike.re ⟪V (V Ω), h i Ω⟫_ℂ) := by
    rw [hT]
    simp only [LinearMap.sum_apply, inner_sum, map_sum, sum_sub_distrib]
  rw [h1, h2]
  refine sum_le_sum fun i _ ↦ ?_
  have h3 : RCLike.re ⟪V Ω, h i (V Ω)⟫_ℂ - RCLike.re ⟪V (V Ω), h i Ω⟫_ℂ =
      RCLike.re ⟪W i Ω, h i (W i Ω)⟫_ℂ - RCLike.re ⟪W i (W i Ω), h i Ω⟫_ℂ := by
    have f1 : ⟪W i Ω, h i (R i Ω)⟫_ℂ = ⟪W i (R i Ω), h i Ω⟫_ℂ := by
      rw [← c1, ← hR, c2]
    have f2 : RCLike.re ⟪R i Ω, h i (W i Ω)⟫_ℂ = RCLike.re ⟪W i (R i Ω), h i Ω⟫_ℂ := by
      rw [← f1, hsw, hh]
    have f3 : ⟪R i Ω, h i (R i Ω)⟫_ℂ = ⟪R i (R i Ω), h i Ω⟫_ℂ := by
      rw [← c1, ← hR]
    rw [hWR i]
    simp only [LinearMap.add_apply, map_add, inner_add_left, inner_add_right, f1, f2, f3, c2]
    ring
  rw [h3]
  have g1 : RCLike.re ⟪W i Ω, h i (W i Ω)⟫_ℂ ≤ η i * ω i ^ 2 := by
    have b1 := hω i Ω
    rw [hΩ, mul_one] at b1
    calc _ ≤ ‖W i Ω‖ * ‖h i (W i Ω)‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖W i Ω‖ * (η i * ‖W i Ω‖) := mul_le_mul_of_nonneg_left (hη i _) (norm_nonneg _)
      _ = η i * ‖W i Ω‖ ^ 2 := by ring
      _ ≤ _ := by
        have : 0 ≤ η i := by simpa [hΩ] using (norm_nonneg _).trans (hη i Ω)
        gcongr
  have g2 : -RCLike.re ⟪W i (W i Ω), h i Ω⟫_ℂ ≤ η i * ω i ^ 2 := by
    have b1 := hω i Ω
    have b2 := hη i Ω
    rw [hΩ, mul_one] at b1 b2
    calc _ ≤ ‖W i (W i Ω)‖ * ‖h i Ω‖ := (neg_le_abs _).trans
          ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
      _ ≤ (ω i * ω i) * η i := mul_le_mul
        ((hω i _).trans (mul_le_mul_of_nonneg_left b1 (hω0 i))) b2 (norm_nonneg _)
        (mul_self_nonneg _)
      _ = _ := by ring
  linarith

/-- **Lipschitz slopes.** Let `E` have at each point of an interval, for small steps, a bound
from below by a line with the slope `v` minus a parabola with the constant `κ`. Then
`v t - v u ≤ 2 κ (u - t)` for all `t ≤ u`. -/
theorem slope_sub_le {E v : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) {κ s₀ : ℝ} (hs₀ : 0 < s₀)
    (h2 : ∀ t ∈ I, ∀ u ∈ I, |u - t| ≤ s₀ → E t + (u - t) * v t - κ * (u - t) ^ 2 ≤ E u) {t u : ℝ}
    (ht : t ∈ I) (hu : u ∈ I) (htu : t ≤ u) : v t - v u ≤ 2 * κ * (u - t) := by
  rcases htu.eq_or_lt with rfl | htu
  · simp
  obtain ⟨n, hn⟩ := exists_nat_gt ((u - t) / s₀)
  have hn0 : (0 : ℝ) < n := (div_pos (sub_pos.2 htu) hs₀).trans hn
  set d := (u - t) / n with hd
  have hd0 : 0 < d := div_pos (sub_pos.2 htu) hn0
  have hds : d ≤ s₀ := by
    rw [hd, div_le_iff₀ hn0]
    rw [div_lt_iff₀ hs₀] at hn
    linarith
  have hnd : n * d = u - t := mul_div_cancel₀ _ hn0.ne'
  have key : ∀ k : ℕ, k ≤ n → v t - v (t + k * d) ≤ 2 * κ * (k * d) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h3 := ih (by omega)
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hk
      push_cast at hk' ⊢
      have m1 : t + k * d ∈ I := hI.out ht hu ⟨by nlinarith [k.cast_nonneg (α := ℝ)],
        by nlinarith⟩
      have m2 : t + (k + 1) * d ∈ I := hI.out ht hu ⟨by nlinarith [k.cast_nonneg (α := ℝ)],
        by nlinarith⟩
      have e1 : t + (k + 1) * d - (t + k * d) = d := by ring
      have e2 : t + k * d - (t + (k + 1) * d) = -d := by ring
      have h4 := h2 _ m1 _ m2 (by rwa [e1, abs_of_pos hd0])
      have h5 := h2 _ m2 _ m1 (by rwa [e2, abs_neg, abs_of_pos hd0])
      rw [e1] at h4
      rw [e2] at h5
      have h6 : d * (v (t + k * d) - v (t + (k + 1) * d)) ≤ d * (2 * κ * d) := by linarith
      have h7 := le_of_mul_le_mul_left h6 hd0
      linarith
  have h3 := key n le_rfl
  rwa [hnd, add_sub_cancel] at h3

/-- **The limit of energies with uniformly Lipschitz slopes is differentiable**, at every interior
point `t` of the interval. -/
theorem exists_hasDerivAt {E v : ℕ → ℝ → ℝ} {e : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    {κ : ℝ} {s₀ : ℕ → ℝ} (hs₀ : ∀ n, 0 < s₀ n)
    (h1 : ∀ n, ∀ t ∈ I, ∀ u ∈ I, E n u ≤ E n t + (u - t) * v n t)
    (h2 : ∀ n, ∀ t ∈ I, ∀ u ∈ I, |u - t| ≤ s₀ n →
      E n t + (u - t) * v n t - κ * (u - t) ^ 2 ≤ E n u)
    (he : ∀ t ∈ I, Tendsto (fun n ↦ E n t) atTop (𝓝 (e t))) {t : ℝ} (ht : I ∈ 𝓝 t) :
    ∃ e', HasDerivAt e e' t := by
  have htI : t ∈ I := mem_of_mem_nhds ht
  -- the parabola for all steps
  have h3 : ∀ n, ∀ u ∈ I, E n t + (u - t) * v n t - 2 * κ * (u - t) ^ 2 ≤ E n u := fun n u hu ↦ by
    have h4 := h1 n u hu t htI
    rcases le_total t u with h5 | h5
    · have h6 := mul_le_mul_of_nonneg_left (slope_sub_le hI (hs₀ n) (h2 n) htI hu h5)
        (sub_nonneg.2 h5)
      linarith
    · have h6 := mul_le_mul_of_nonneg_left (slope_sub_le hI (hs₀ n) (h2 n) hu htI h5)
        (sub_nonneg.2 h5)
      linarith
  -- a limit of the slopes
  obtain ⟨r, hr, hrI⟩ := Metric.mem_nhds_iff.1 ht
  have hp : t + r / 2 ∈ I := hrI <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have hm : t - r / 2 ∈ I := hrI <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
    linarith
  obtain ⟨B, hB⟩ : ∃ B, ∀ n, v n t ∈ Set.Icc (-B) B := by
    obtain ⟨B₁, hB₁⟩ := ((he _ hp).sub (he t htI)).bddBelow_range
    obtain ⟨B₂, hB₂⟩ := ((he _ hm).sub (he t htI)).bddBelow_range
    refine ⟨(|B₁| + |B₂|) / (r / 2), fun n ↦ ?_⟩
    have b1 := hB₁ (Set.mem_range_self n)
    have b2 := hB₂ (Set.mem_range_self n)
    have b3 := h1 n t htI _ hp
    have b4 := h1 n t htI _ hm
    have b5 := neg_abs_le B₁
    have b6 := neg_abs_le B₂
    simp only [add_sub_cancel_left, sub_sub_cancel_left] at b1 b2 b3 b4
    have r2 : 0 < r / 2 := by linarith
    constructor
    · rw [← neg_div, div_le_iff₀ r2]
      linarith [abs_nonneg B₂]
    · rw [le_div_iff₀ r2]
      linarith [abs_nonneg B₁]
  obtain ⟨e', -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hB
  refine ⟨e', ?_⟩
  have k1 : ∀ u ∈ I, e u ≤ e t + (u - t) * e' := fun u hu ↦
    le_of_tendsto_of_tendsto' ((he u hu).comp hφ.tendsto_atTop)
      (((he t htI).comp hφ.tendsto_atTop).add (hlim.const_mul (u - t))) fun n ↦ h1 _ t htI u hu
  have k2 : ∀ u ∈ I, e t + (u - t) * e' - 2 * κ * (u - t) ^ 2 ≤ e u := fun u hu ↦
    le_of_tendsto_of_tendsto' ((((he t htI).comp hφ.tendsto_atTop).add
      (hlim.const_mul (u - t))).sub_const _) ((he u hu).comp hφ.tendsto_atTop) fun n ↦ h3 _ u hu
  rw [hasDerivAt_iff_isLittleO]
  have hO : (fun u ↦ e u - e t - (u - t) • e') =O[𝓝 t] fun u ↦ (u - t) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (2 * |κ|) ?_
    filter_upwards [ht] with u hu
    have l1 := k1 u hu
    have l2 := k2 u hu
    have l3 := mul_le_mul_of_nonneg_right (le_abs_self κ) (sq_nonneg (u - t))
    have l4 := mul_nonneg (abs_nonneg κ) (sq_nonneg (u - t))
    rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u - t)), abs_le]
    constructor <;> linarith
  refine hO.trans_isLittleO ?_
  have h5 : (fun u ↦ (u - t) ^ 2) = fun u ↦ (u - t) * (u - t) := funext fun u ↦ sq _
  rw [h5]
  refine (Asymptotics.isLittleO_of_tendsto ?_ ?_)
  · intro u hu
    rw [hu, mul_zero]
  · have h6 : Tendsto (fun u : ℝ ↦ u - t) (𝓝 t) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 t)).sub_const t
    refine h6.congr fun u ↦ ?_
    by_cases h : u - t = 0
    · simp [h]
    · field_simp

end LGT.GapCurvature

end

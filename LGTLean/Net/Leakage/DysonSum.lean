/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Dyson
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The sum of the Dyson series on a filtration

Let the time-dependent operator `B` climb the filtration `F 0 ≤ F 1 ≤ …` one step at a time with
rates `c n` (`ManyBody.Leakage.IsStep`), and let the bounds `(∏_{j<n} c j) |t|ⁿ / n!` of the Dyson
terms be summable for every `t`. For `x ∈ F 0` the sum of the series
(`ManyBody.Leakage.dysonSum`) is a continuous curve and a weak solution of `ψ' = B ψ`, `ψ 0 = x`
(`ManyBody.Leakage.IsStep.isWeakSolution_dysonSum`). If `B` is skew-symmetric on the union of the
`F n`, the curve has constant norm (`ManyBody.Leakage.IsStep.norm_dysonSum`): the terms of total
order `N ≥ 1` of `⟪ψ, ψ⟫` have derivative zero. This is the existence part of the evolution with
an unbounded generator constructed in `LGTLean.Net.Leakage.Existence`.

This file mentions no gauge theory and belongs in QICLean.
-/

open MeasureTheory intervalIntegral Filter Topology Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

namespace Leakage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The sum of the Dyson series of the vector `x`. -/
def dysonSum (B : ℝ → E →ₗ[ℂ] E) (x : E) (t : ℝ) : E := ∑' n, dysonTerm B x n t

/-- Integrals of inner products pass to pointwise limits of curves that are uniformly bounded on
the interval of integration. -/
theorem tendsto_integral_inner {g : ℝ → E} (hg : Continuous g) {f : ℕ → ℝ → E} {ψ : ℝ → E}
    (hf : ∀ n, Continuous (f n)) {t M : ℝ} (hM : ∀ n s, |s| ≤ |t| → ‖f n s‖ ≤ M)
    (hlim : ∀ s, Tendsto (fun n ↦ f n s) atTop (𝓝 (ψ s))) :
    Tendsto (fun n ↦ ∫ s in 0..t, ⟪g s, f n s⟫_ℂ) atTop (𝓝 (∫ s in 0..t, ⟪g s, ψ s⟫_ℂ)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖ * M)
    (Eventually.of_forall fun n ↦ (hg.inner (hf n)).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ ?_)
    ((hg.norm.mul continuous_const).intervalIntegrable _ _)
    (Eventually.of_forall fun s _ ↦ tendsto_const_nhds.inner (hlim s))
  have hst : |s| ≤ |t| := by
    rcases Set.mem_uIoc.1 hs with h | h
    · rw [abs_of_pos h.1, abs_of_pos (h.1.trans_le h.2)]; exact h.2
    · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.le.trans h.2)]; exact neg_le_neg h.1.le
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM n s hst) (norm_nonneg _))

namespace IsStep

variable [CompleteSpace E] {F : ℕ → Submodule ℂ E} [∀ n, (F n).HasOrthogonalProjection]
  {c : ℕ → ℝ} {B : ℝ → E →ₗ[ℂ] E} {x : E}

theorem summable_dysonTerm (hB : IsStep F c B) (hc : ∀ n, 0 ≤ c n) (hx : x ∈ F 0) {t : ℝ}
    (hsum : Summable (stepBound c t)) : Summable fun n ↦ dysonTerm B x n t :=
  Summable.of_norm_bounded (hsum.mul_right ‖x‖) fun n ↦ hB.norm_dysonTerm_le hc hx n t

/-- The sum of the Dyson series is a continuous curve. -/
theorem continuous_dysonSum (hB : IsStep F c B) (hc : ∀ n, 0 ≤ c n) (hx : x ∈ F 0)
    (hsum : ∀ t, Summable (stepBound c t)) : Continuous (dysonSum B x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hcont : ContinuousOn (dysonSum B x) (Metric.ball 0 (|t₀| + 1)) := by
    refine continuousOn_tsum (fun n ↦ (hB.continuous_dysonTerm hx n).continuousOn)
      ((hsum (|t₀| + 1)).mul_right ‖x‖) fun n t ht ↦ ?_
    refine (hB.norm_dysonTerm_le hc hx n t).trans
      (mul_le_mul_of_nonneg_right (stepBound_mono_time hc ?_ n) (norm_nonneg _))
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    rw [abs_of_nonneg (by positivity : 0 ≤ |t₀| + 1)]
    exact ht.le
  refine hcont.continuousAt (Metric.isOpen_ball.mem_nhds ?_)
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  exact lt_add_one _

/-- **The sum of the Dyson series is a weak solution.** -/
theorem isWeakSolution_dysonSum (hB : IsStep F c B) (hc : ∀ n, 0 ≤ c n) (hx : x ∈ F 0)
    (hsum : ∀ t, Summable (stepBound c t)) {Bd : ℝ → E → E} (hadj : IsFormalAdjoint F B Bd)
    (hBd : ∀ n y, y ∈ F n → Continuous fun s ↦ Bd s y) :
    IsWeakSolution F Bd x (dysonSum B x) where
  integrable n y hy t :=
    ((hBd n y hy).inner (hB.continuous_dysonSum hc hx hsum)).intervalIntegrable _ _
  inner_eq m y hy t := by
    have hlim : ∀ s, Tendsto (fun N ↦ ∑ n ∈ range N, dysonTerm B x n s) atTop
        (𝓝 (dysonSum B x s)) := fun s ↦
      (hB.summable_dysonTerm hc hx (hsum s)).hasSum.tendsto_sum_nat
    have hbound : ∀ N s, |s| ≤ |t| → ‖∑ n ∈ range N, dysonTerm B x n s‖ ≤
        (∑' n, stepBound c t n) * ‖x‖ := by
      intro N s hs
      refine (norm_sum_le _ _).trans ?_
      rw [← tsum_mul_right]
      refine (Finset.sum_le_sum fun n _ ↦ (hB.norm_dysonTerm_le hc hx n s).trans
        (mul_le_mul_of_nonneg_right (stepBound_mono_time hc hs n) (norm_nonneg _))).trans ?_
      exact ((hsum t).mul_right _).sum_le_tsum _ fun n _ ↦
        mul_nonneg (stepBound_nonneg hc t n) (norm_nonneg _)
    have h1 := (tendsto_integral_inner (hBd m y hy)
      (fun N ↦ continuous_finsetSum (range N) fun n _ ↦ hB.continuous_dysonTerm hx n) hbound
      hlim).const_add ⟪y, x⟫_ℂ
    have h2 : Tendsto (fun N ↦ ⟪y, ∑ n ∈ range (N + 1), dysonTerm B x n t⟫_ℂ) atTop
        (𝓝 ⟪y, dysonSum B x t⟫_ℂ) :=
      tendsto_const_nhds.inner ((tendsto_add_atTop_iff_nat 1).2 (hlim t))
    refine tendsto_nhds_unique h2 (h1.congr fun N ↦ ?_)
    rw [sum_range_succ', inner_add_right, dysonTerm_zero, inner_sum, add_comm]
    congr 1
    simp_rw [inner_sum]
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
      ((hBd m y hy).inner (hB.continuous_dysonTerm hx n)).intervalIntegrable _ _]
    exact sum_congr rfl fun n _ ↦
      (IsWeakSolution.inner_dysonTerm_succ hB hx hadj hy n t).symm

theorem hasDerivAt_dysonTerm_succ (hB : IsStep F c B) (hx : x ∈ F 0) (n : ℕ) (t : ℝ) :
    HasDerivAt (dysonTerm B x (n + 1)) (B t (dysonTerm B x n t)) t :=
  ((hB.continuous_apply_dysonTerm hx n).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- For a skew-symmetric generator the terms of total order `N ≥ 1` of `⟪ψ, ψ⟫` cancel. -/
theorem sum_antidiagonal_inner_dysonTerm (hB : IsStep F c B) (hx : x ∈ F 0)
    (hskew : IsFormalAdjoint F B fun t y ↦ -B t y) (N : ℕ) (t : ℝ) :
    ∑ p ∈ antidiagonal (N + 1), ⟪dysonTerm B x p.1 t, dysonTerm B x p.2 t⟫_ℂ = 0 := by
  -- the derivatives of the Dyson terms
  let D : ℕ → ℝ → E := fun n t ↦ Nat.casesOn n 0 fun n ↦ B t (dysonTerm B x n t)
  have hD : ∀ n t, HasDerivAt (dysonTerm B x n) (D n t) t := by
    intro n t
    cases n with
    | zero => exact hasDerivAt_const t x
    | succ n => exact hB.hasDerivAt_dysonTerm_succ hx n t
  let f : ℝ → ℂ := fun t ↦
    ∑ p ∈ antidiagonal (N + 1), ⟪dysonTerm B x p.1 t, dysonTerm B x p.2 t⟫_ℂ
  have hf : ∀ t, HasDerivAt f 0 t := by
    intro t
    have h := HasDerivAt.fun_sum (u := antidiagonal (N + 1)) fun p _ ↦
      (hD p.1 t).inner ℂ (hD p.2 t)
    convert h using 1
    rw [sum_add_distrib, Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ]
    have hD0 : D 0 t = 0 := rfl
    have hDs : ∀ n, D (n + 1) t = B t (dysonTerm B x n t) := fun _ ↦ rfl
    simp only [hD0, hDs, inner_zero_right, inner_zero_left, zero_add]
    rw [← sum_add_distrib]
    refine (sum_eq_zero fun p _ ↦ ?_).symm
    have := hskew t p.1 p.2 _ _ (hB.dysonTerm_mem hx p.1 t) (hB.dysonTerm_mem hx p.2 t)
    rw [← this, inner_neg_left]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt)
    (fun t ↦ (hf t).deriv) t 0
  change f t = 0
  rw [hconst]
  refine sum_eq_zero fun p hp ↦ ?_
  have hzero : ∀ n, dysonTerm B x (n + 1) 0 = 0 := fun n ↦ by
    rw [dysonTerm_succ, intervalIntegral.integral_same]
  rcases p with ⟨i, j⟩
  cases i with
  | succ i => simp [hzero]
  | zero =>
    have : j = N + 1 := by simpa using hp
    simp [this, hzero]

/-- **The Dyson series of a skew-symmetric generator preserves the norm.** -/
theorem norm_dysonSum (hB : IsStep F c B) (hc : ∀ n, 0 ≤ c n) (hx : x ∈ F 0) {t : ℝ}
    (hsum : Summable (stepBound c t)) (hskew : IsFormalAdjoint F B fun t y ↦ -B t y) :
    ‖dysonSum B x t‖ = ‖x‖ := by
  set a : ℕ → E := fun n ↦ dysonTerm B x n t with ha
  have hs : Summable fun n ↦ ‖a n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hB.norm_dysonTerm_le hc hx n t)
      (hsum.mul_right ‖x‖)
  have hprod : Summable fun p : ℕ × ℕ ↦ ⟪a p.1, a p.2⟫_ℂ :=
    Summable.of_norm_bounded (hs.mul_of_nonneg hs (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _)
      fun p ↦ norm_inner_le_norm _ _
  have h1 : ∑' p : ℕ × ℕ, ⟪a p.1, a p.2⟫_ℂ = ⟪dysonSum B x t, dysonSum B x t⟫_ℂ := by
    rw [hprod.tsum_prod]
    have hr : ∀ i, ∑' j, ⟪a i, a j⟫_ℂ = ⟪a i, dysonSum B x t⟫_ℂ := fun i ↦
      ((innerSL ℂ (a i)).hasSum hs.of_norm.hasSum).tsum_eq
    simp_rw [hr]
    exact (hs.of_norm.hasSum.mapL ((innerSL ℂ).flip (dysonSum B x t))).tsum_eq
  have h2 : ∑' p : ℕ × ℕ, ⟪a p.1, a p.2⟫_ℂ = ⟪x, x⟫_ℂ := by
    have hsig : Summable fun q : Σ n : ℕ, antidiagonal n ↦
        ⟪a (q.2 : ℕ × ℕ).1, a (q.2 : ℕ × ℕ).2⟫_ℂ :=
      HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 hprod
    have he : ∑' p : ℕ × ℕ, ⟪a p.1, a p.2⟫_ℂ = ∑' q : Σ n : ℕ, antidiagonal n,
        ⟪a (q.2 : ℕ × ℕ).1, a (q.2 : ℕ × ℕ).2⟫_ℂ :=
      (HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq fun p : ℕ × ℕ ↦ ⟪a p.1, a p.2⟫_ℂ).symm
    rw [he, hsig.tsum_sigma' fun n ↦ (hasSum_fintype _).summable]
    have hn : ∀ n, ∑' p : antidiagonal n, ⟪a (p : ℕ × ℕ).1, a (p : ℕ × ℕ).2⟫_ℂ =
        ∑ p ∈ antidiagonal n, ⟪a p.1, a p.2⟫_ℂ := fun n ↦ by
      rw [tsum_fintype, ← sum_coe_sort (antidiagonal n) fun p ↦ ⟪a p.1, a p.2⟫_ℂ]
    refine (tsum_congr hn).trans ?_
    rw [tsum_eq_single 0]
    · simp [ha]
    · intro n hn0
      obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      exact hB.sum_antidiagonal_inner_dysonTerm hx hskew N t
  have h := h1.symm.trans h2
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

end IsStep

end Leakage

end ManyBody

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Global solutions of differential equations with a Lipschitz field

Let `f : ℝ → 𝓔 → 𝓔` be a time-dependent field on a Banach space, Lipschitz in the state with one
constant for all times and continuous in the time for every fixed state. Then `w' = f(t, w)` has a
solution on the whole line for every initial value
(`LGT.exists_forall_hasDerivAt_of_lipschitzWith`), and only one, by Mathlib's
`ODE_solution_unique_univ`. The local theorem of Picard and Lindelöf in Mathlib gives a solution on
a short interval; for the global statement the series of the differences of the Picard iterates is
summed on every bounded interval, where the `n`-th difference is at most
`M K^n |t - t₀|^(n+1) / (n+1)!`.

For `f(t, w) = A(t) w` with bounded operators `A(t)`, bounded uniformly in `t` and strongly
continuous, the series is the Dyson series. It is used in `LGTLean/Reduction/Propagator.lean` for
the interaction picture, where `A(t)` is not continuous in the operator norm.

The statement mentions no gauge theory and no quantum mechanics; it belongs in Mathlib.

## Main results

* `LGT.exists_forall_hasDerivAt_of_lipschitzWith` — **existence of a global solution**.
-/

open scoped NNReal
open Filter Topology MeasureTheory Set

namespace LGT

variable {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔]

/-- The integral of a function bounded by `c |s - t₀|^n`. -/
private theorem norm_integral_le_of_norm_le_pow {F : ℝ → 𝓔} {c t₀ t : ℝ} {n : ℕ}
    (hF : ∀ s ∈ uIoc t₀ t, ‖F s‖ ≤ c * |s - t₀| ^ n) :
    ‖∫ s in t₀..t, F s‖ ≤ c * (|t - t₀| ^ (n + 1) / (n + 1)) := by
  rw [intervalIntegral.norm_intervalIntegral_eq, ← integral_pow_abs_sub_uIoc,
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
    ((ae_restrict_mem measurableSet_uIoc).mono hF)

/-- **Existence of a global solution.** Let `f(t, ·)` be Lipschitz with the constant `K` for every
time `t`, and let `f(·, x)` be continuous for every `x`. Then for every `t₀` and `x₀` there is
`w : ℝ → 𝓔` with `w(t₀) = x₀` and `w'(t) = f(t, w(t))` for all `t`. -/
theorem exists_forall_hasDerivAt_of_lipschitzWith [CompleteSpace 𝓔] {f : ℝ → 𝓔 → 𝓔} {K : ℝ≥0}
    (hf : ∀ t, LipschitzWith K (f t)) (hc : ∀ x, Continuous fun t ↦ f t x) (t₀ : ℝ) (x₀ : 𝓔) :
    ∃ w : ℝ → 𝓔, w t₀ = x₀ ∧ ∀ t, HasDerivAt w (f t (w t)) t := by
  have hfc : ∀ {w : ℝ → 𝓔}, Continuous w → Continuous fun t ↦ f t (w t) := fun {w} hw ↦
    (continuous_prod_of_continuous_lipschitzWith' (Function.uncurry f) K hf hc).comp
      (continuous_id.prodMk hw)
  -- the Picard iterates
  let W : ℕ → ℝ → 𝓔 := fun n ↦ Nat.rec (fun _ ↦ x₀) (fun _ w t ↦ x₀ + ∫ s in t₀..t, f s (w s)) n
  have hW0 : ∀ t, W 0 t = x₀ := fun _ ↦ rfl
  have hWs : ∀ n t, W (n + 1) t = x₀ + ∫ s in t₀..t, f s (W n s) := fun _ _ ↦ rfl
  have hWt : ∀ n, W n t₀ = x₀ := fun n ↦ by
    cases n with
    | zero => rfl
    | succ n => rw [hWs, intervalIntegral.integral_same, add_zero]
  have hder : ∀ n, Continuous (W n) → ∀ t, HasDerivAt (W (n + 1)) (f t (W n t)) t :=
    fun n hn t ↦ ((hfc hn).integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add x₀
  have hWc : ∀ n, Continuous (W n) := fun n ↦ by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact continuous_iff_continuousAt.2 fun t ↦ (hder n ih t).continuousAt
  -- the derivatives of the differences of two iterates
  let D : ℕ → ℝ → 𝓔 := fun n t ↦ Nat.casesOn n (f t x₀) fun n ↦ f t (W (n + 1) t) - f t (W n t)
  have hD0 : ∀ t, D 0 t = f t x₀ := fun _ ↦ rfl
  have hDs : ∀ n t, D (n + 1) t = f t (W (n + 1) t) - f t (W n t) := fun _ _ ↦ rfl
  have hDder : ∀ n t, HasDerivAt (fun t ↦ W (n + 1) t - W n t) (D n t) t := fun n t ↦ by
    cases n with
    | zero => simpa only [hW0, hD0] using (hder 0 (hWc 0) t).sub_const x₀
    | succ n => exact (hder (n + 1) (hWc (n + 1)) t).fun_sub (hder n (hWc n) t)
  have hDint : ∀ n t, W (n + 1) t - W n t = ∫ s in t₀..t, D n s := fun n t ↦ by
    cases n with
    | zero => simp only [hWs, hW0, hD0, add_sub_cancel_left]
    | succ n =>
      simp only [hDs]
      rw [intervalIntegral.integral_sub ((hfc (hWc (n + 1))).intervalIntegrable t₀ t)
        ((hfc (hWc n)).intervalIntegrable t₀ t), hWs (n + 1), hWs n, add_sub_add_left_eq_sub]
  have hbound : ∀ {T M : ℝ}, (∀ s, |s - t₀| ≤ T → ‖f s x₀‖ ≤ M) → ∀ n t, |t - t₀| ≤ T →
      ‖D n t‖ ≤ M * K ^ n / n.factorial * |t - t₀| ^ n := fun {T M} hM n ↦ by
    induction n with
    | zero => intro t ht; simpa [hD0] using hM t ht
    | succ n ih =>
      intro t ht
      have h1 : ‖W (n + 1) t - W n t‖ ≤
          M * K ^ n / n.factorial * (|t - t₀| ^ (n + 1) / (n + 1)) := by
        rw [hDint]
        refine norm_integral_le_of_norm_le_pow fun s hs ↦ ih s (le_trans ?_ ht)
        exact abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      calc ‖D (n + 1) t‖ ≤ K * ‖W (n + 1) t - W n t‖ := by
            rw [hDs]
            exact (hf t).norm_sub_le _ _
        _ ≤ K * (M * K ^ n / n.factorial * (|t - t₀| ^ (n + 1) / (n + 1))) :=
            mul_le_mul_of_nonneg_left h1 K.property
        _ = _ := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
            field_simp
            ring
  -- the sum of the differences
  have key : ∀ t, HasDerivAt (fun z ↦ ∑' n, (W (n + 1) z - W n z)) (∑' n, D n t) t ∧
      (Summable fun n ↦ D n t) ∧ Summable fun n ↦ W (n + 1) t - W n t := fun t ↦ by
    set T := |t - t₀| + 1 with hT
    obtain ⟨M, hM⟩ : ∃ M, ∀ s ∈ Metric.closedBall t₀ T, ‖f s x₀‖ ≤ M :=
      (isCompact_closedBall t₀ T).exists_bound_of_continuousOn (hc x₀).continuousOn
    have hM' : ∀ s, |s - t₀| ≤ T → ‖f s x₀‖ ≤ M := fun s hs ↦
      hM s (by rwa [Metric.mem_closedBall, Real.dist_eq])
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' t₀ (by rw [sub_self, abs_zero]; positivity))
    have hu : Summable fun n : ℕ ↦ M * ((K * T) ^ n / n.factorial) :=
      (Real.summable_pow_div_factorial _).mul_left M
    have hg' : ∀ n, ∀ s ∈ Metric.ball t₀ T, ‖D n s‖ ≤ M * ((K * T) ^ n / n.factorial) :=
      fun n s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        refine (hbound hM' n s hs.le).trans ?_
        rw [mul_pow, mul_div_assoc, mul_assoc, div_mul_eq_mul_div]
        gcongr
    have ht : t ∈ Metric.ball t₀ T := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_add_one _
    have hpre := (convex_ball t₀ T).isPreconnected
    have h0 : t₀ ∈ Metric.ball t₀ T := Metric.mem_ball_self (by positivity)
    have hs0 : Summable fun n ↦ W (n + 1) t₀ - W n t₀ := by
      simpa only [hWt, sub_self] using summable_zero
    exact ⟨hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball hpre (fun n y _ ↦ hDder n y)
        hg' h0 hs0 ht, .of_norm_bounded hu fun n ↦ hg' n t ht,
      summable_of_summable_hasDerivAt_of_isPreconnected hu Metric.isOpen_ball hpre
        (fun n y _ ↦ hDder n y) hg' h0 hs0 ht⟩
  refine ⟨fun t ↦ x₀ + ∑' n, (W (n + 1) t - W n t), by simp only [hWt, sub_self, tsum_zero,
    add_zero], fun t ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := key t
  refine (h1.const_add x₀).congr_deriv ?_
  -- the limit of the iterates, and of the field along the iterates
  have hlim : Tendsto (fun N ↦ W N t) atTop (𝓝 (x₀ + ∑' n, (W (n + 1) t - W n t))) := by
    refine (h3.hasSum.tendsto_sum_nat.const_add x₀).congr fun N ↦ ?_
    rw [Finset.sum_range_sub (fun n ↦ W n t), hW0, add_sub_cancel]
  have hsum : ∀ N, ∑ n ∈ Finset.range (N + 1), D n t = f t (W N t) := fun N ↦ by
    rw [Finset.sum_range_succ', hD0]
    simp only [hDs]
    rw [Finset.sum_range_sub (fun n ↦ f t (W n t)), hW0, sub_add_cancel]
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 h2.hasSum.tendsto_sum_nat) ?_
  simp only [hsum]
  exact ((hf t).continuous.tendsto _).comp hlim

end LGT

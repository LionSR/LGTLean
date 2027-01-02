/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ObservationLaw

/-!
# Tail bounds for a position distribution from exponential moments

Let `f` be a normalized wave function on a countable set `T`, `∑ t, |f t|² = 1`, and let `x : T → ℝ`
be an observable. For `u > 0`, `ManyBody.observationLaw` with the function `t ↦ x t / u` is the
distribution of `x / u`, that is, the image of the probabilities `|f t|²`. This file bounds the
probability of `|x / u| ≥ a` by the moments `m(s) = ∑ t, e^{2 s x t} |f t|²`. In the applications
`u` is the time and `x` the position.

## Main results

* `ManyBody.observationLaw_le_exp`: if `m(±s) ≤ e^b` with `s ≥ 0`, the probability is at most
  `2 e^{b - 2 s u a}`.
* `ManyBody.observationLaw_le_exp_of_cube`: if `m(r) ≤ exp (2 u (|r| V + C |r|³))` for
  `|r| < R / 2`, then the probability of `|x| ≥ V u + d` is at most
  `2 exp (-d min (R / 4, √(d / (2 C u))))`. So the distribution has a width of order `(C u)^{1/3}`
  beyond `V u`, and an exponential tail for large `d`.
* `ManyBody.observationLaw_exp_lower`: a lower bound `e^{-b}` for the probability, from a lower
  bound for `m(r)` and an upper bound for `m(2 r)`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace ManyBody

private theorem one_le_exp_pair {x a s : ℝ} (hs : 0 ≤ s) (hx : a ≤ |x|) :
    1 ≤ Real.exp (-(2 * s * a)) * (Real.exp (2 * s * x) + Real.exp (2 * -s * x)) := by
  rw [mul_add, ← Real.exp_add, ← Real.exp_add]
  rcases le_abs.mp hx with h | h
  · refine le_trans (Real.one_le_exp_iff.mpr ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * s by positivity)]
  · refine le_trans (Real.one_le_exp_iff.mpr ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * s by positivity)]

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **A two-sided Chernoff bound.** If `∑ t, e^{2 r x t} |f t|² ≤ e^b` for `r = s` and `r = -s`,
`s ≥ 0`, then the probability of `|x / u| ≥ a` is at most `2 e^{b - 2 s u a}`. -/
theorem observationLaw_le_exp {f : T → ℂ}
    (hf : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂Measure.count = 1)
    {x : T → ℝ} {u a s b : ℝ} (hu : 0 < u) (hs : 0 ≤ s)
    (h : ∀ r : ℝ, |r| = s → ∃ m, HasSum
      (fun t ↦ Real.exp (2 * r * x t) * ‖f t‖ ^ 2) m ∧ m ≤ Real.exp b) :
    (observationLaw Measure.count f hf (measurable_of_countable
      (fun t ↦ x t / u)) : Measure ℝ) {y | a ≤ |y|} ≤
      ENNReal.ofReal (2 * Real.exp (b - 2 * s * (u * a))) := by
  classical
  obtain ⟨p, hp, hp'⟩ := h s (abs_of_nonneg hs)
  obtain ⟨n, hn, hn'⟩ := h (-s) ((abs_neg _).trans (abs_of_nonneg hs))
  have ht := (hp.add hn).mul_left (Real.exp (-(2 * s * (u * a))))
  have he : Real.exp (-(2 * s * (u * a))) * (p + n) ≤ 2 * Real.exp (b - 2 * s * (u * a)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hp' hn')
      (Real.exp_pos (-(2 * s * (u * a)))).le]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal he)
  rw [← ht.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ht.summable]
  have hm := measurable_of_countable (fun t ↦ x t / u)
  have ha : MeasurableSet {y : ℝ | a ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [observationLaw, ProbabilityMeasure.coe_mk, Measure.map_apply hm ha,
    withDensity_apply _ (hm ha), ← lintegral_indicator (hm ha), lintegral_count]
  refine tsum_le_tsum fun t ↦ ?_
  rw [Set.indicator_apply]
  split
  · rename_i hxt
    change a ≤ |x t / u| at hxt
    rw [abs_div, abs_of_pos hu, le_div_iff₀ hu, mul_comm] at hxt
    apply ENNReal.ofReal_le_ofReal
    rw [← add_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_exp_pair hs hxt)
  · exact bot_le

/-- If `∑ t, e^{2 r x t} |f t|² ≤ exp (2 u (|r| V + C |r|³))` for all `|r| < R / 2`, then for
`d > 0` the probability of `|x / u| ≥ V + d / u` is at most
`2 exp (-d min (R / 4, √(d / (2 C u))))`. The Chernoff bound is used at
`s = min (R / 4, √(d / (2 C u)))`, which lies in the interval where the moments are bounded. -/
theorem observationLaw_le_exp_of_cube {f : T → ℂ}
    (hf : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂Measure.count = 1) {x : T → ℝ}
    {u V R C d : ℝ} (hu : 0 < u) (hR : 0 < R) (hC : 0 < C) (hd : 0 < d)
    (h : ∀ r : ℝ, |r| < R / 2 → ∃ m, HasSum
      (fun t ↦ Real.exp (2 * r * x t) * ‖f t‖ ^ 2) m ∧
        m ≤ Real.exp (2 * u * (|r| * V + C * |r| ^ 3))) :
    (observationLaw Measure.count f hf (measurable_of_countable
      (fun t ↦ x t / u)) : Measure ℝ) {y | V + d / u ≤ |y|} ≤
      ENNReal.ofReal (2 * Real.exp (-d * min (R / 4) (Real.sqrt (d / (2 * C * u))))) := by
  let s := min (R / 4) (Real.sqrt (d / (2 * C * u)))
  have hs : 0 ≤ s := by unfold s; positivity
  have hsr : s < R / 2 := (min_le_left _ _).trans_lt (by linarith)
  refine (observationLaw_le_exp hf hu hs (b := 2 * u * (s * V + C * s ^ 3)) ?_).trans ?_
  · intro r hr
    simpa only [hr] using h r (hr.trans_lt hsr)
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hs₂ : s ^ 2 ≤ d / (2 * C * u) :=
    (pow_le_pow_left₀ hs (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  have hs₃ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).1 hs₂) hs
  rw [mul_add u V, mul_div_cancel₀ _ hu.ne']
  change _ ≤ -d * s
  linarith

private theorem exp_le_indicator {x r a u b : ℝ} (hu : 0 < u) (w : ℝ) (hw : 0 ≤ w) :
    Real.exp (2 * r * x) * w ≤
      Real.exp (2 * |r| * (u * a)) * w + Real.exp (2 * |r| * (u * a) + b) *
        (if a ≤ |x / u| then w else 0) +
      Real.exp (-(2 * |r| * (u * a) + b)) * (Real.exp (2 * (2 * r) * x) * w) := by
  split
  · by_cases hx : 2 * r * x ≤ 2 * |r| * (u * a) + b
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) hw).trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hw
  · rename_i hx
    rw [abs_div, abs_of_pos hu, le_div_iff₀ hu] at hx
    have h₁ : r * x ≤ |r| * (u * a) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm u a]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) (abs_nonneg _)
    rw [mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hw).trans
      (le_add_of_nonneg_right (by positivity))

/-- **A lower tail estimate from two exponential moments.** Let `m` and `n` be the values of
`∑ t, e^{2 s x t} |f t|²` at `s = r` and `s = 2 r`, for a real number `r` of any sign. If
`m ≥ 3 e^{2 |r| u a}` and `n ≤ e^{4 |r| u a + b}`, then the probability of `|x / u| ≥ a` is at least
`e^{-b}`. -/
theorem observationLaw_exp_lower {f : T → ℂ}
    (hf : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂Measure.count = 1)
    (h₀ : HasSum (fun t ↦ ‖f t‖ ^ 2) 1) {x : T → ℝ} {u a r b m n : ℝ} (hu : 0 < u)
    (hm : HasSum (fun t ↦ Real.exp (2 * r * x t) * ‖f t‖ ^ 2) m)
    (hn : HasSum (fun t ↦ Real.exp (2 * (2 * r) * x t) * ‖f t‖ ^ 2) n)
    (h₁ : 3 * Real.exp (2 * |r| * (u * a)) ≤ m)
    (h₂ : n ≤ Real.exp (2 * (2 * |r| * (u * a)) + b)) :
    ENNReal.ofReal (Real.exp (-b)) ≤ (observationLaw Measure.count f hf
      (measurable_of_countable (fun t ↦ x t / u)) : Measure ℝ) {y | a ≤ |y|} := by
  classical
  let S := (fun t ↦ x t / u) ⁻¹' {y | a ≤ |y|}
  let q := 2 * |r| * (u * a)
  let p := ∑' t, S.indicator (fun y ↦ ‖f y‖ ^ 2) t
  have hp := h₀.summable.indicator S
  have h₃ : m ≤ Real.exp q * 1 + Real.exp (q + b) * p + Real.exp (-(q + b)) * n := by
    refine hasSum_le (fun t ↦ ?_) hm (((h₀.mul_left (Real.exp q)).add
      (hp.hasSum.mul_left (Real.exp (q + b)))).add (hn.mul_left (Real.exp (-(q + b)))))
    rw [Set.indicator_apply]
    simpa only [S, q, mem_preimage, mem_ofPred_eq] using
      exp_le_indicator (r := r) (x := x t) (a := a) (b := b) hu _ (sq_nonneg ‖f t‖)
  have h₄ : Real.exp (-(q + b)) * n ≤ Real.exp q := by
    refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    dsimp [q]
    congr 1
    ring
  have h₅ : Real.exp (-b) ≤ p := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (q + b))
    rw [← Real.exp_add, add_neg_cancel_right]
    change 3 * Real.exp q ≤ m at h₁
    linarith
  have hmeas := measurable_of_countable (fun t ↦ x t / u)
  have ha : MeasurableSet {y : ℝ | a ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  refine (ENNReal.ofReal_le_ofReal h₅).trans_eq ?_
  dsimp only [p]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun t ↦ Set.indicator_nonneg
    (fun _ _ ↦ sq_nonneg _) _) hp, observationLaw, ProbabilityMeasure.coe_mk,
    Measure.map_apply hmeas ha, withDensity_apply _ (hmeas ha),
    ← lintegral_indicator (hmeas ha), lintegral_count]
  apply tsum_congr
  intro t
  by_cases ht : t ∈ S
  · exact (congrArg ENNReal.ofReal (Set.indicator_of_mem ht _)).trans
      (Set.indicator_of_mem ht (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))).symm
  · rw [Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
    exact (Set.indicator_of_notMem ht (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))).symm

end ManyBody

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.FilterRate
import QICLean.Analysis.Real.StretchedExponentialSummability

/-!
# A logarithmic choice of the filter index

The bounds of the spectral flow with filter index `p` decay like `exp (-(a / p) x ^ (p / (p + 1)))`
in the distance `x`. This file collects the elementary inequalities for the choice
`p = adaptiveIndex x = ⌊log (1 + x)⌋ + 1`, for which the decay becomes almost exponential. Put

    logScale x = 1 + log (1 + x),    nearLinear x = x / logScale x.

For `x ≥ 0` we have `1 ≤ adaptiveIndex x ≤ logScale x`, and `x ≤ e x ^ (p / (p + 1))` for
`p = adaptiveIndex x`. Hence `(a / p) x ^ (p / (p + 1)) ≥ (a / e) nearLinear x` for `a ≥ 0`.

Powers of the logarithm are absorbed by a small part of the exponent: for `A ≥ 0` and `b > 0`,

    A (logScale x) ^ k ≤ logCost A b k + b x,
    A (logScale x) ^ k ≤ logCost A b (k + 1) + b · nearLinear x.

## Main definitions

* `SpectralFilter.logScale`, `SpectralFilter.nearLinear`, `SpectralFilter.adaptiveIndex`.
* `SpectralFilter.logCost`: the constant in the last two bounds.

## Main results

* `SpectralFilter.rpow_adaptiveIndex`: `x ≤ e x ^ (p / (p + 1))` for `p = adaptiveIndex x`.
* `SpectralFilter.logScale_pow_le`, `SpectralFilter.logScale_pow_le_nearLinear`.
-/

noncomputable section

namespace SpectralFilter

variable {x y a b A : ℝ}

/-- The function `1 + log (1 + x)`, which is at least one for `x ≥ 0`. -/
def logScale (x : ℝ) : ℝ := 1 + Real.log (1 + x)

/-- The function `x / (1 + log (1 + x))`. -/
def nearLinear (x : ℝ) : ℝ := x / logScale x

theorem one_le_logScale (hx : 0 ≤ x) : 1 ≤ logScale x :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right hx))

theorem logScale_pos (hx : 0 ≤ x) : 0 < logScale x := zero_lt_one.trans_le (one_le_logScale hx)

theorem logScale_mono (hx : 0 ≤ x) (h : x ≤ y) : logScale x ≤ logScale y :=
  add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))

theorem nearLinear_nonneg (hx : 0 ≤ x) : 0 ≤ nearLinear x := div_nonneg hx (logScale_pos hx).le

theorem nearLinear_le (hx : 0 ≤ x) : nearLinear x ≤ x := div_le_self hx (one_le_logScale hx)

/-- The function `x / (1 + log (1 + x))` is increasing on `x ≥ 0`. -/
theorem nearLinear_mono (hx : 0 ≤ x) (h : x ≤ y) : nearLinear x ≤ nearLinear y := by
  rw [nearLinear, nearLinear, div_le_div_iff₀ (logScale_pos hx) (logScale_pos (hx.trans h))]
  have hy := hx.trans h
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + y) / (1 + x))
  rw [Real.log_div (by positivity) (by positivity), div_sub_one (by positivity),
    le_div_iff₀ (by positivity)] at h1
  have h2 := Real.log_le_log (by positivity : 0 < 1 + x) (by linarith : 1 + x ≤ 1 + y)
  have h3 := mul_le_mul_of_nonneg_right h (Real.log_nonneg (le_add_of_nonneg_right hx))
  unfold logScale
  linarith

/-- For `x ≥ 0` and `0 ≤ a ≤ 1`, `a · nearLinear x ≤ nearLinear (a x)`. -/
theorem mul_nearLinear_le (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a * nearLinear x ≤ nearLinear (a * x) := by
  rw [nearLinear, nearLinear, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity)
    (logScale_pos (by positivity)) (logScale_mono (by positivity) (mul_le_of_le_one_left hx ha'))

/-- The index `⌊log (1 + x)⌋ + 1`. -/
def adaptiveIndex (x : ℝ) : ℕ := ⌊Real.log (1 + x)⌋₊ + 1

theorem adaptiveIndex_pos (x : ℝ) : 1 ≤ adaptiveIndex x := Nat.succ_pos _

/-- For `x ≥ 0` the index `⌊log (1 + x)⌋ + 1` is at most `1 + log (1 + x)`. -/
theorem adaptiveIndex_le (hx : 0 ≤ x) : (adaptiveIndex x : ℝ) ≤ logScale x := by
  rw [adaptiveIndex, Nat.cast_add, Nat.cast_one, add_comm, logScale]
  exact add_le_add le_rfl (Nat.floor_le (Real.log_nonneg (le_add_of_nonneg_right hx)))

/-- For `0 ≤ x ≤ y` and `p = adaptiveIndex y`, `x ≤ e x ^ (p / (p + 1))`. -/
theorem rpow_adaptiveIndex_of_le (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ≤ Real.exp 1 * x ^ kernelExponent (adaptiveIndex y) := by
  let p := adaptiveIndex y
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    positivity
  have h1 : Real.log x ≤ p + (1 : ℝ) := by
    have h2 := Nat.lt_floor_add_one (Real.log (1 + y))
    have h3 := Real.log_le_log h (hxy.trans (le_add_of_nonneg_left zero_le_one))
    unfold p adaptiveIndex
    push_cast
    linarith
  have h2 : x ^ (1 / ((p : ℝ) + 1)) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos h, Real.exp_le_exp, one_div, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), one_mul]
    exact h1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 (by positivity))
  change x = _ * x ^ kernelExponent p
  rw [← Real.rpow_add h, kernelExponent, ← add_div, add_comm (1 : ℝ),
    div_self (by positivity), Real.rpow_one]

/-- For `x ≥ 0` and `p = adaptiveIndex x`, `x ≤ e x ^ (p / (p + 1))`. -/
theorem rpow_adaptiveIndex (hx : 0 ≤ x) :
    x ≤ Real.exp 1 * x ^ kernelExponent (adaptiveIndex x) :=
  rpow_adaptiveIndex_of_le hx le_rfl

/-- An explicit constant `c` with `A (logScale x) ^ k ≤ c + b x` for all `x ≥ 0`. -/
def logCost (A b : ℝ) (k : ℕ) : ℝ :=
  (A * Real.stretchedPolynomialBound (1 / 2) 1 k) ^ 2 / (4 * b) + b

theorem logCost_nonneg (A : ℝ) (hb : 0 < b) (k : ℕ) : 0 ≤ logCost A b k := by
  unfold logCost
  positivity

/-- For `A ≥ 0`, `b > 0` and `x ≥ 0`, `A (logScale x) ^ k ≤ logCost A b k + b x`. -/
theorem logScale_pow_le (hA : 0 ≤ A) (hb : 0 < b) (k : ℕ) (hx : 0 ≤ x) :
    A * logScale x ^ k ≤ logCost A b k + b * x := by
  let t := Real.log (1 + x)
  let u := Real.exp (1 / 2 * t)
  let K := Real.stretchedPolynomialBound (1 / 2) 1 k
  have h1 := Real.one_add_pow_mul_exp_neg_rpow_le (by norm_num : (0 : ℝ) < 1 / 2)
    zero_lt_one k (Real.log_nonneg (le_add_of_nonneg_right hx))
  rw [Real.rpow_one, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    add_comm (Real.log _)] at h1
  have hu : u ^ 2 = 1 + x := by
    rw [sq, show u = Real.exp (1 / 2 * t) from rfl, ← Real.exp_add,
      show 1 / 2 * t + 1 / 2 * t = t by ring, show t = Real.log (1 + x) from rfl,
      Real.exp_log (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 hA).trans ?_
  change A * (K * u) ≤ (A * K) ^ 2 / (4 * b) + b + b * x
  field_simp
  nlinarith only [sq_nonneg (A * K - 2 * b * u), congrArg (fun w ↦ 4 * b ^ 2 * w) hu]

/-- For `A ≥ 0`, `b > 0` and `x ≥ 0`,
`A (logScale x) ^ k ≤ logCost A b (k + 1) + b · nearLinear x`. -/
theorem logScale_pow_le_nearLinear (hA : 0 ≤ A) (hb : 0 < b) (k : ℕ) (hx : 0 ≤ x) :
    A * logScale x ^ k ≤ logCost A b (k + 1) + b * nearLinear x := by
  have h1 := logScale_pow_le hA hb (k + 1) hx
  rw [pow_succ, ← mul_assoc, ← le_div_iff₀ (logScale_pos hx), add_div, mul_div_assoc] at h1
  exact h1.trans (add_le_add (div_le_self (logCost_nonneg A hb _) (one_le_logScale hx)) le_rfl)

end SpectralFilter

end

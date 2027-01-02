/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.FilterRate
import QICLean.Analysis.Real.StretchedExponentialSummability

/-!
# Almost exponential decay by choosing the filter locally

Given a term of size `exp(A p^k - (a/p) x^(p/(p+1)))` for every positive integer `p`,
take `p = 1 + floor(log(1+x))`. The bound becomes `C exp(-b x / (1+log(1+x)))`.
All constants and the choice of index for each distance are explicit.

This belongs with the spectral filters in QICLean once their interface settles.
-/

noncomputable section

namespace SpectralFilter

variable {x y a b A : ℝ}

/-- A positive logarithmic scale on the nonnegative axis. -/
def logScale (x : ℝ) : ℝ := 1 + Real.log (1 + x)

/-- The almost linear exponent `x/(1+log(1+x))`. -/
def nearLinear (x : ℝ) : ℝ := x / logScale x

theorem one_le_logScale (hx : 0 ≤ x) : 1 ≤ logScale x :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right hx))

theorem logScale_pos (hx : 0 ≤ x) : 0 < logScale x := zero_lt_one.trans_le (one_le_logScale hx)

theorem logScale_mono (hx : 0 ≤ x) (h : x ≤ y) : logScale x ≤ logScale y :=
  add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))

theorem nearLinear_nonneg (hx : 0 ≤ x) : 0 ≤ nearLinear x := div_nonneg hx (logScale_pos hx).le

theorem nearLinear_le (hx : 0 ≤ x) : nearLinear x ≤ x := div_le_self hx (one_le_logScale hx)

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

theorem mul_nearLinear_le (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a * nearLinear x ≤ nearLinear (a * x) := by
  rw [nearLinear, nearLinear, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity)
    (logScale_pos (by positivity)) (logScale_mono (by positivity) (mul_le_of_le_one_left hx ha'))

/-- The logarithmic choice of filter index. -/
def adaptiveIndex (x : ℝ) : ℕ := ⌊Real.log (1 + x)⌋₊ + 1

theorem adaptiveIndex_pos (x : ℝ) : 1 ≤ adaptiveIndex x := Nat.succ_pos _

theorem adaptiveIndex_le (hx : 0 ≤ x) : (adaptiveIndex x : ℝ) ≤ logScale x := by
  rw [adaptiveIndex, Nat.cast_add, Nat.cast_one, add_comm, logScale]
  exact add_le_add le_rfl (Nat.floor_le (Real.log_nonneg (le_add_of_nonneg_right hx)))

/-- Up to the prescribed distance the fractional power loses at most a factor of `e`. -/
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

theorem rpow_adaptiveIndex (hx : 0 ≤ x) :
    x ≤ Real.exp 1 * x ^ kernelExponent (adaptiveIndex x) :=
  rpow_adaptiveIndex_of_le hx le_rfl

/-- Explicit intercept of a linear bound on a polynomial in `logScale`. -/
def logCost (A b : ℝ) (k : ℕ) : ℝ :=
  (A * Real.stretchedPolynomialBound (1 / 2) 1 k) ^ 2 / (4 * b) + b

theorem logCost_nonneg (A : ℝ) (hb : 0 < b) (k : ℕ) : 0 ≤ logCost A b k := by
  unfold logCost
  positivity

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

/-- Absorb a term polynomial in `log x` using a fraction of the almost linear exponent. -/
theorem logScale_pow_le_nearLinear (hA : 0 ≤ A) (hb : 0 < b) (k : ℕ) (hx : 0 ≤ x) :
    A * logScale x ^ k ≤ logCost A b (k + 1) + b * nearLinear x := by
  have h1 := logScale_pow_le hA hb (k + 1) hx
  rw [pow_succ, ← mul_assoc, ← le_div_iff₀ (logScale_pos hx), add_div, mul_div_assoc] at h1
  exact h1.trans (add_le_add (div_le_self (logCost_nonneg A hb _) (one_le_logScale hx)) le_rfl)

end SpectralFilter

end

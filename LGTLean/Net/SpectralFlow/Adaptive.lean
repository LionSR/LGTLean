/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.LogScale

/-!
# Almost exponential decay from filters of variable index

Put `logScale x = 1 + log (1 + x)`, `nearLinear x = x / logScale x`, and let
`p = adaptiveIndex x = ⌊log (1 + x)⌋ + 1`. Suppose that a quantity is bounded by
`B_p exp (-(a / p) x ^ (p / (p + 1)))` for every index `p ≥ 1`, where `a > 0`, `A ≥ 0` and
`B_p ≤ exp (A p ^ k)`. With the index chosen at the given distance `x ≥ 0` the bound is at most

    C exp (-a' · nearLinear x),    a' = adaptiveRate a = a / (2 e),

where `C = adaptiveCost A a k` does not depend on `x`. Half of the rate `a / e` available at this
index is used to absorb `exp (A p ^ k)`. Similarly a power `x ^ m` is absorbed by half of the rate.

## Main definitions

* `SpectralFilter.adaptiveRate`, `SpectralFilter.adaptiveCost`: the constants `a'` and `C`.
* `SpectralFilter.volumeCost`: the constant for absorbing `x ^ m`.

## Main results

* `SpectralFilter.adaptive_le`: the bound above.
* `SpectralFilter.absorb_volume`: a power times an almost exponential function.
-/

noncomputable section

namespace SpectralFilter

variable {x a A B : ℝ} {k : ℕ}

/-- The rate `a / (2 e)`, half of the rate that the index `adaptiveIndex x` guarantees. -/
def adaptiveRate (a : ℝ) : ℝ := a / (2 * Real.exp 1)

theorem adaptiveRate_pos (ha : 0 < a) : 0 < adaptiveRate a := by
  unfold adaptiveRate
  positivity

/-- The prefactor in `adaptive_le`, which depends on `A`, `a` and `k` but not on the distance. -/
def adaptiveCost (A a : ℝ) (k : ℕ) : ℝ :=
  Real.exp (logCost A (adaptiveRate a) (k + 1))

theorem adaptiveCost_pos (A a : ℝ) (k : ℕ) : 0 < adaptiveCost A a k := Real.exp_pos _

/-- For `a > 0`, `x ≥ 0` and `p = adaptiveIndex x`,
`2 · adaptiveRate a · nearLinear x ≤ (a / p) x ^ (p / (p + 1))`. -/
theorem nearLinear_le_adaptive (ha : 0 < a) (hx : 0 ≤ x) :
    2 * adaptiveRate a * nearLinear x ≤
      a / adaptiveIndex x * x ^ kernelExponent (adaptiveIndex x) := by
  have h1 := rpow_adaptiveIndex hx
  have h2 := adaptiveIndex_le hx
  have h3 : 0 < (adaptiveIndex x : ℝ) := by exact_mod_cast adaptiveIndex_pos x
  rw [adaptiveRate, nearLinear]
  refine le_trans (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left hx h3 h2).trans
    (div_le_div_of_nonneg_right h1 h3.le)) (by positivity)) (le_of_eq ?_)
  field_simp

/-- **The bound at the index adapted to the distance.** Let `A ≥ 0`, `a > 0`, `x ≥ 0`,
`p = adaptiveIndex x` and `B ≤ exp (A p ^ k)`. Then `B exp (-(a / p) x ^ (p / (p + 1)))` is at most
`adaptiveCost A a k * exp (-(adaptiveRate a * nearLinear x))`. -/
theorem adaptive_le (hA : 0 ≤ A) (ha : 0 < a) (hx : 0 ≤ x)
    (hB : B ≤ Real.exp (A * (adaptiveIndex x : ℝ) ^ k)) :
    B * Real.exp (-(a / adaptiveIndex x * x ^ kernelExponent (adaptiveIndex x))) ≤
      adaptiveCost A a k * Real.exp (-(adaptiveRate a * nearLinear x)) := by
  have h1 := logScale_pow_le_nearLinear hA (adaptiveRate_pos ha) k hx
  have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (adaptiveIndex_le hx) k) hA).trans h1
  refine (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le).trans ?_
  rw [adaptiveCost, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [nearLinear_le_adaptive ha hx]

/-- The prefactor in `absorb_volume`. -/
def volumeCost (a : ℝ) (m : ℕ) : ℝ := Real.exp (logCost m (a / 2) 2)

theorem volumeCost_pos (a : ℝ) (m : ℕ) : 0 < volumeCost a m := Real.exp_pos _

/-- For `a > 0` and `x ≥ 0`,
`x ^ m exp (-a · nearLinear x) ≤ volumeCost a m * exp (-(a / 2) · nearLinear x)`. -/
theorem absorb_volume (ha : 0 < a) (m : ℕ) (hx : 0 ≤ x) :
    x ^ m * Real.exp (-(a * nearLinear x)) ≤
      volumeCost a m * Real.exp (-(a / 2 * nearLinear x)) := by
  have h1 : x ≤ Real.exp (logScale x) :=
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans
      ((Real.exp_log (by positivity : 0 < 1 + x)).symm.le.trans
        (Real.exp_le_exp.2 (le_add_of_nonneg_left zero_le_one)))
  have h2 := logScale_pow_le_nearLinear (Nat.cast_nonneg m) (half_pos ha) 1 hx
  rw [pow_one] at h2
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h1 m) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul, volumeCost, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

end SpectralFilter

end

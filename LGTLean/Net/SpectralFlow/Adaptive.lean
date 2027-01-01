/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.LogScale

/-!
# Adaptive almost exponential estimates

A polynomial cost in the logarithm of the prefactor allows optimization with a single
logarithmic index. Polynomial volume factors can then be absorbed at half the rate.

This belongs with the spectral filters in QICLean once their interface settles.
-/

noncomputable section

namespace SpectralFilter

variable {x a A B : ℝ} {k : ℕ}

/-- Half the guaranteed rate at the logarithmic index. -/
def adaptiveRate (a : ℝ) : ℝ := a / (2 * Real.exp 1)

theorem adaptiveRate_pos (ha : 0 < a) : 0 < adaptiveRate a := by
  unfold adaptiveRate
  positivity

/-- Size-independent prefactor for an index cost `exp(A p^k)`. -/
def adaptiveCost (A a : ℝ) (k : ℕ) : ℝ :=
  Real.exp (logCost A (adaptiveRate a) (k + 1))

theorem adaptiveCost_pos (A a : ℝ) (k : ℕ) : 0 < adaptiveCost A a k := Real.exp_pos _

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

/-- **Optimize at a prescribed distance.** No index-dependent constant is hidden
in the conclusion. -/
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

/-- Extra prefactor to absorb a polynomial of degree `m` in the separation. -/
def volumeCost (a : ℝ) (m : ℕ) : ℝ := Real.exp (logCost m (a / 2) 2)

theorem volumeCost_pos (a : ℝ) (m : ℕ) : 0 < volumeCost a m := Real.exp_pos _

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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.LogScale

/-!
# A spacing that gives exponential decay in the number of tests

Let `p = adaptiveIndex x = ⌊log (1 + x)⌋ + 1` and let `a > 0`, `C ≥ 0`. We give a number
`N = testSpacing a C`, independent of `x`, such that for all `k ≥ 1` with `p k ≤ x`

    C exp (-(a / p) (N p k) ^ (p / (p + 1))) ≤ 4 ^ (-k) / 64.

Thus a stretched exponential with the rate `a / p`, evaluated at a distance proportional to `p k`,
is exponentially small in `k`, with one index `p` for all `k ≤ x / p`. In the applications `k` is
the number of regions in which an operator is tested, and the left-hand side bounds a commutator.

## Main definitions

* `SpectralFilter.testSpacing`: the number `N`.

## Main results

* `SpectralFilter.testSpacing_spec`: the inequality.
-/

open Real

noncomputable section

namespace SpectralFilter

variable {x a C u : ℝ} {k : ℕ}

/-- The coefficient `N` of the spacing `N p k` in `testSpacing_spec`, a perfect square depending
only on the rate `a` and the prefactor `C`. -/
def testSpacing (a C : ℝ) : ℕ :=
  (⌈Real.exp 1 * (Real.log (1 + 64 * C) + Real.log 4) / a⌉₊ + 1) ^ 2

theorem testSpacing_pos (a C : ℝ) : 0 < testSpacing a C := by
  unfold testSpacing
  positivity

private theorem scaled_power (b : ℕ)
    (hk : (adaptiveIndex x : ℝ) * k ≤ x) :
    (b + 1 : ℝ) * ((adaptiveIndex x : ℝ) * k) ≤ Real.exp 1 *
      (((b + 1 : ℝ) ^ 2 * ((adaptiveIndex x : ℝ) * k)) ^ kernelExponent (adaptiveIndex x)) := by
  let p := adaptiveIndex x
  have h := rpow_adaptiveIndex_of_le (show 0 ≤ (adaptiveIndex x : ℝ) * k by positivity) hk
  have h1 : b + 1 ≤ ((b + 1 : ℝ) ^ 2) ^ kernelExponent p := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    exact Real.self_le_rpow_of_one_le (by simp) (by
      push_cast
      linarith [half_le_kernelExponent (adaptiveIndex_pos x)])
  rw [Real.mul_rpow (by positivity) (by positivity), mul_left_comm (Real.exp 1)]
  exact mul_le_mul h1 h (by positivity) (by positivity)

private theorem test_decay (hC : 0 ≤ C) (hk : 1 ≤ k)
    (h : (Real.log (1 + 64 * C) + Real.log 4) * k ≤ u) :
    C * Real.exp (-u) ≤ (1 / 4 : ℝ) ^ k / 64 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.log (1 + 64 * C) + k * Real.log 4 ≤ u := by
    linarith [le_mul_of_one_le_right (Real.log_nonneg (by linarith : 1 ≤ 1 + 64 * C)) hk']
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_natCast_mul,
    Real.exp_log (by norm_num)] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_pow, one_pow]
  have hu := Real.exp_pos u
  field_simp
  linarith only [h2, show (0 : ℝ) ≤ 4 ^ k by positivity]

/-- Let `a > 0`, `C ≥ 0`, `k ≥ 1`, `p = adaptiveIndex x` and `p k ≤ x`. Then
`C exp (-(a / p) (N p k) ^ (p / (p + 1))) ≤ 4 ^ (-k) / 64` with `N = testSpacing a C`. -/
theorem testSpacing_spec (ha : 0 < a) (hC : 0 ≤ C) (hk : 1 ≤ k)
    (h : (adaptiveIndex x : ℝ) * k ≤ x) :
    C * Real.exp (-(a / adaptiveIndex x * ((testSpacing a C : ℝ) *
      ((adaptiveIndex x : ℝ) * k)) ^ kernelExponent (adaptiveIndex x))) ≤
        (1 / 4 : ℝ) ^ k / 64 := by
  let d := Real.log (1 + 64 * C) + Real.log 4
  let b := ⌈Real.exp 1 * d / a⌉₊
  let p := adaptiveIndex x
  have hp : (0 : ℝ) < p := by exact_mod_cast adaptiveIndex_pos x
  have h1 : Real.exp 1 * d ≤ ((b : ℝ) + 1) * a :=
    (div_le_iff₀ ha).1 ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (p : ℝ) * k by positivity)
  have h3 := mul_le_mul_of_nonneg_left (scaled_power b h) ha.le
  apply test_decay hC hk
  rw [testSpacing]
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (Real.exp_pos 1)
  unfold p b d at *
  linarith only [h2, h3]

end SpectralFilter

end

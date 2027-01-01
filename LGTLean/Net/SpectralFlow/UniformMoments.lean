/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.FilterRate
import QICLean.Analysis.Real.StretchedExponentialSummability

/-!
# Polynomial control of moments in the filter index

The natural time scale is at most a constant times `p`. Rescale by `p` before taking
any sums or integrals. The `k`-th absolute moment then costs `O(p^(k+1))` uniformly.
The same estimate controls the polynomial weights in the propagation argument.

This belongs with the spectral filters in QICLean when their interface settles.
-/

open Finset MeasureTheory

noncomputable section

namespace SpectralFilter

variable {a x s : ℝ} {p : ℕ}

private theorem index_le (hp : 1 ≤ p) :
    (p : ℝ) ≤ 2 * (p : ℝ) ^ kernelExponent p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : (p : ℝ) ^ (1 / ((p : ℝ) + 1)) ≤ 2 := by
    refine (Real.rpow_le_rpow_iff (by positivity) (by norm_num)
      (by positivity : (0 : ℝ) < p + 1)).mp ?_
    rw [one_div, Real.rpow_inv_rpow hp'.le (by positivity), Real.rpow_add_one
      (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    have h2 : (p : ℝ) ≤ 2 ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1
    (by positivity : 0 ≤ (p : ℝ) ^ kernelExponent p))
  rw [← Real.rpow_add hp', kernelExponent, ← add_div, add_comm (1 : ℝ),
    div_self (by positivity), Real.rpow_one]

/-- Coefficient of the polynomial moment estimate. -/
def scaleCost (a : ℝ) (k : ℕ) : ℝ :=
  Real.exp (a / 2) * Real.stretchedPolynomialBound (a / 2) (1 / 2) (k + 2)

theorem scaleCost_nonneg (a : ℝ) (k : ℕ) : 0 ≤ scaleCost a k :=
  mul_nonneg (Real.exp_pos _).le (Real.stretchedPolynomialBound_nonneg ..)

/-- A common integrable envelope on the rescaled axis. -/
theorem scale_le (hp : 1 ≤ p) (ha : 0 < a) (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k * Real.exp (-(a / p * x ^ kernelExponent p)) ≤
      scaleCost a k * p ^ k * (1 / (1 + x / p) ^ 2) := by
  let u := x / p
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ^ (1 / 2 : ℝ) ≤ 1 + u ^ kernelExponent p := by
    rcases le_total u 1 with h | h
    · exact (Real.rpow_le_one hu h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (le_add_of_nonneg_right (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le h (half_le_kernelExponent hp)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h1 : a / 2 * u ^ kernelExponent p ≤ a / p * x ^ kernelExponent p := by
    have h2 := mul_le_mul_of_nonneg_right (index_le hp)
      (by positivity : 0 ≤ u ^ kernelExponent p)
    conv_rhs => rw [show x = (p : ℝ) * u by unfold u; field_simp,
      Real.mul_rpow (Nat.cast_nonneg _) hu]
    field_simp
    linarith
  have h2 : Real.exp (-(a / p * x ^ kernelExponent p)) ≤
      Real.exp (a / 2) * Real.exp (-(a / 2 * u ^ (1 / 2 : ℝ))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hu' ha.le]
  have h3 : 1 + x ≤ (p : ℝ) * (u + 1) := by
    rw [mul_add, show (p : ℝ) * u = x by unfold u; field_simp]
    linarith
  rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) h3 k) h2
      (Real.exp_pos _).le (by positivity)) (sq_nonneg (1 + u))) ?_
  have h4 := Real.one_add_pow_mul_exp_neg_rpow_le (half_pos ha)
    (by norm_num : (0 : ℝ) < 1 / 2) (k + 2) hu
  unfold scaleCost
  convert mul_le_mul_of_nonneg_left h4
    (by positivity : 0 ≤ Real.exp (a / 2) * (p : ℝ) ^ k) using 1
  · rw [mul_pow, pow_add]
    ring
  · ring

private theorem scaled_sum_le (hp : 1 ≤ p) (N : ℕ) :
    (∑ n ∈ range N, 1 / (1 + (n : ℝ) / p) ^ 2) ≤ 2 * (p : ℝ) := by
  let f (n : ℕ) : ℝ := 2 * p ^ 2 / (p + n : ℝ)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h (n : ℕ) : 1 / (1 + (n : ℝ) / p) ^ 2 ≤ f n - f (n + 1) := by
    have h1 : (p : ℝ) + n + 1 ≤ 2 * (p + n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    unfold f
    push_cast
    rw [show 1 + (n : ℝ) / p = (p + n : ℝ) / p by field_simp]
    rw [← add_assoc]
    field_simp
    linarith
  refine (sum_le_sum (fun n _ ↦ h n)).trans ?_
  rw [sum_range_sub']
  refine (sub_le_self _ (by unfold f; positivity)).trans_eq ?_
  unfold f
  push_cast
  field_simp
  ring

/-- Discrete moments in any polynomial degree, with explicit index dependence. -/
theorem tsum_scale_le (hp : 1 ≤ p) (ha : 0 < a) (k : ℕ) :
    ∑' n : ℕ, (1 + (n : ℝ)) ^ k * Real.exp (-(a / p) * (n : ℝ) ^ kernelExponent p) ≤
      2 * scaleCost a k * p ^ (k + 1) := by
  have h := Real.summable_nat_pow_mul_exp_neg_mul_rpow k
    (by positivity : 0 < a / (p : ℝ)) (kernelExponent_pos hp)
  apply le_of_tendsto h.hasSum.tendsto_sum_nat
  refine Filter.Eventually.of_forall fun N ↦ ?_
  simp only [neg_mul]
  refine (sum_le_sum (fun n _ ↦ scale_le hp ha (Nat.cast_nonneg n) k)).trans ?_
  rw [← mul_sum]
  have := scaleCost_nonneg a k
  exact (mul_le_mul_of_nonneg_left (scaled_sum_le hp N)
    (by positivity)).trans_eq (by rw [pow_succ]; ring)

end SpectralFilter

end

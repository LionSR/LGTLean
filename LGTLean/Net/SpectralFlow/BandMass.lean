/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BandProduct

/-!
# Lower bounds for the integral of the product filter

With `f_{p,s} = spectralKernel p s`, the Fourier transform of the cutoff `spectralCutoff p s`
supported in `[-s, s]`, the product filter `bandProduct p s = f_{1, 2s/3} f_{p, s/3}` has the
integral `bandMass p s`. To normalize it we need lower bounds on this integral. For `p ≥ 1` and
`s > 0`,

    e⁻¹ f_{p, s/3}(0) ≤ bandMass p s,    c(s) / p ≤ bandMass p s,

with `c(s) = massFloor s > 0` independent of `p`. Since `|f_{p,s}(t)| ≤ f_{p,s}(0)`, the first bound
shows that the normalized product is at most `e |f_{1, 2s/3}(t)|`, uniformly in `p`. The second one
loses a factor `p` and is used for large times.

## Main definitions

* `SpectralFilter.massFloor`: the constant `c(s)`.

## Main results

* `SpectralFilter.kernel_zero_le_bandMass`: the first bound.
* `SpectralFilter.massFloor_le`: the second bound.
-/

open MeasureTheory Real

noncomputable section

namespace SpectralFilter

variable {p : ℕ} {s y : ℝ}

private theorem cutoff_lower (hp : 1 ≤ p) (hs : 0 < s) (hy : |y| ≤ s / (2 * p)) :
    exp (-1) ≤ spectralCutoff p s y := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 := (le_div_iff₀ (by positivity)).1 hy
  have h1 : |y| < s := by nlinarith [abs_nonneg y]
  have h2 : |y / s| ≤ 1 := by rw [abs_div, abs_of_pos hs, div_le_one hs]; exact h1.le
  have h3 : (y / s) ^ 2 ≤ |y| / s := by
    rw [← sq_abs, ← abs_of_pos hs, ← abs_div]
    rw [abs_of_pos hs, sq]
    exact mul_le_of_le_one_left (abs_nonneg _) h2
  have h4 : (p : ℝ) * (y / s) ^ 2 ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hs]
    linarith
  have h5 : 1 / 2 ≤ (1 - (y / s) ^ 2) ^ p := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by nlinarith [sq_abs (y / s), abs_nonneg (y / s)]) p)
    linarith
  have h6 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) h5
  rw [spectralCutoff, ite_eq_left h1, ← Real.exp_add, Real.exp_le_exp]
  simp only [one_div, inv_inv] at h6
  linarith

/-- For `p ≥ 1` and `s > 0`, the kernel has its maximal absolute value at time zero:
`|f_{p,s}(t)| ≤ f_{p,s}(0)`. -/
theorem abs_spectralKernel_le_zero_time (hp : 1 ≤ p) (hs : 0 < s) (t : ℝ) :
    |spectralKernel p s t| ≤ spectralKernel p s 0 := by
  unfold spectralKernel
  simp only [zero_mul, cos_zero, mul_one]
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_spectralCutoff hp hs)
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spectralCutoff_nonneg ..)]
  exact mul_le_of_le_one_right (spectralCutoff_nonneg ..) (abs_cos_le_one _)

/-- For `p ≥ 1` and `s > 0`, the integral of the product filter is at least `e⁻¹ f_{p, s/3}(0)`. -/
theorem kernel_zero_le_bandMass (hp : 1 ≤ p) (hs : 0 < s) :
    exp (-1) * spectralKernel p (s / 3) 0 ≤ bandMass p s := by
  have h1 := continuous_spectralCutoff (p := 1) le_rfl (by positivity : 0 < 2 * s / 3)
  have h2 := continuous_spectralCutoff hp (by positivity : 0 < s / 3)
  unfold spectralKernel bandMass
  simp only [zero_mul, cos_zero, mul_one]
  rw [mul_left_comm, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono
    ((integrable_spectralCutoff hp (by positivity)).const_mul _)
    ((h2.mul (h1.comp continuous_neg)).integrable_of_hasCompactSupport
      (hasCompactSupport_spectralCutoff ..).mul_right) ?_) (by positivity)
  intro y
  dsimp only [Function.comp_apply]
  rcases le_total (s / 3) |y| with h | h
  · simp [spectralCutoff_eq_zero_of_le_abs p h]
  rw [mul_comm (exp (-1))]
  refine mul_le_mul_of_nonneg_left (cutoff_lower le_rfl (by positivity) ?_)
    (spectralCutoff_nonneg ..)
  rw [abs_neg, Nat.cast_one]
  linarith

private theorem kernel_zero_lower (hp : 1 ≤ p) (hs : 0 < s) :
    (2 * π)⁻¹ * (s / p * exp (-1)) ≤ spectralKernel p s 0 := by
  let a := s / (2 * p)
  have ha : 0 < a := by unfold a; positivity
  have hi := integrable_spectralCutoff hp hs
  have h : (∫ _y : ℝ in Set.Icc (-a) a, exp (-1)) ≤ ∫ y, spectralCutoff p s y := by
    refine (setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne)) hi.integrableOn
      measurableSet_Icc fun y hy ↦ cutoff_lower hp hs (abs_le.2 hy)).trans ?_
    exact setIntegral_le_integral hi (.of_forall fun _ ↦ spectralCutoff_nonneg ..)
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul,
    show a - -a = s / p by unfold a; ring] at h
  simpa only [spectralKernel, zero_mul, cos_zero, mul_one] using
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 * π)⁻¹)

/-- The constant `e⁻¹ (2 π)⁻¹ (s / 3) e⁻¹`. Divided by `p` it bounds `bandMass p s` from below. -/
def massFloor (s : ℝ) : ℝ := exp (-1) * ((2 * π)⁻¹ * (s / 3 * exp (-1)))

theorem massFloor_pos (hs : 0 < s) : 0 < massFloor s := by unfold massFloor; positivity

/-- For `p ≥ 1` and `s > 0`, `massFloor s / p ≤ bandMass p s`. -/
theorem massFloor_le (hp : 1 ≤ p) (hs : 0 < s) :
    massFloor s / p ≤ bandMass p s := by
  refine le_trans ?_ (kernel_zero_le_bandMass hp hs)
  convert mul_le_mul_of_nonneg_left (kernel_zero_lower hp (by positivity : 0 < s / 3))
    (Real.exp_pos (-1)).le using 1
  unfold massFloor
  ring

theorem bandMass_pos (hp : 1 ≤ p) (hs : 0 < s) : 0 < bandMass p s :=
  lt_of_lt_of_le (div_pos (massFloor_pos hs) (by positivity)) (massFloor_le hp hs)

end SpectralFilter

end

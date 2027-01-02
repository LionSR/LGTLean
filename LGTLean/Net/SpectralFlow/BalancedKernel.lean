/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BandMass

/-!
# A band-limited kernel with uniform moments

Normalize at unit bandwidth and rescale only at the end. The Fourier transform equals
one at zero and vanishes at and beyond the bandwidth. Absolute moments are bounded by
those of a *fixed* order-one filter for all choices of the variable index.

This belongs with the spectral filters in QICLean.
-/

open MeasureTheory Real

noncomputable section

namespace SpectralFilter

variable {p : ℕ} {s x : ℝ}

/-- The product filter at unit bandwidth. -/
def unitKernel (p : ℕ) (t : ℝ) : ℝ :=
  bandProduct p 1 t / bandMass p 1

/-- The product filter rescaled to bandwidth `s`. -/
def balancedKernel (p : ℕ) (s t : ℝ) : ℝ :=
  s * unitKernel p (s * t)

theorem continuous_unitKernel (hp : 1 ≤ p) : Continuous (unitKernel p) :=
  ((continuous_spectralKernel le_rfl (by norm_num : (0 : ℝ) < 2 * 1 / 3)).mul
    (continuous_spectralKernel hp (by norm_num : (0 : ℝ) < 1 / 3))).div_const _

theorem continuous_balancedKernel (hp : 1 ≤ p) (s : ℝ) : Continuous (balancedKernel p s) :=
  continuous_const.mul ((continuous_unitKernel hp).comp (continuous_const.mul continuous_id))

theorem integral_balancedKernel (hp : 1 ≤ p) (hs : 0 < s) :
    ∫ t, balancedKernel p s t = 1 := by
  unfold balancedKernel
  rw [integral_const_mul, Measure.integral_comp_mul_left (unitKernel p),
    abs_inv, abs_of_pos hs, smul_eq_mul]
  unfold unitKernel
  rw [integral_div, integral_bandProduct hp one_pos, div_self (bandMass_pos hp one_pos).ne']
  field_simp

theorem integral_balancedKernel_mul_exp_eq_zero (hp : 1 ≤ p) (hs : 0 < s) (hx : s ≤ |x|) :
    (∫ t : ℝ, (balancedKernel p s t : ℂ) * Complex.exp (t * x * Complex.I)) = 0 := by
  let f := fun t : ℝ ↦ (bandProduct p 1 t : ℂ) * Complex.exp (t * ((x / s : ℝ) : ℂ) * Complex.I)
  have h : ∫ t, f t = 0 :=
    integral_bandProduct_mul_exp_eq_zero hp one_pos (by rwa [abs_div, abs_of_pos hs, one_le_div hs])
  have he (t : ℝ) : (balancedKernel p s t : ℂ) * Complex.exp (t * x * Complex.I) =
      ((s : ℂ) / bandMass p 1) * f (s * t) := by
    have ht : ((s * t : ℝ) : ℂ) * ((x / s : ℝ) : ℂ) = (t : ℂ) * x := by
      rw [← Complex.ofReal_mul, show s * t * (x / s) = t * x by field_simp, Complex.ofReal_mul]
    dsimp only [balancedKernel, unitKernel, f]
    rw [ht, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left f, h, smul_zero, mul_zero]

/-- The short-time majorant costs a factor of at most `e`, uniformly in the index. -/
theorem abs_ratio_le (hp : 1 ≤ p) (t : ℝ) :
    |spectralKernel p (1 / 3) t| / bandMass p 1 ≤ exp 1 := by
  rw [div_le_iff₀ (bandMass_pos hp one_pos), ← inv_mul_le_iff₀ (Real.exp_pos _),
    ← Real.exp_neg]
  exact (mul_le_mul_of_nonneg_left (abs_spectralKernel_le_zero_time hp
    (by norm_num) t) (Real.exp_pos _).le).trans (kernel_zero_le_bandMass hp one_pos)

theorem abs_unitKernel_le (hp : 1 ≤ p) (t : ℝ) :
    |unitKernel p t| ≤ |spectralKernel 1 (2 / 3) t| * exp 1 := by
  rw [unitKernel, bandProduct, mul_one, abs_div, abs_mul, abs_of_pos (bandMass_pos hp one_pos),
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_ratio_le hp t) (abs_nonneg _)

theorem integrable_abs_unitKernel_mul_pow (hp : 1 ≤ p) (j : ℕ) :
    Integrable fun t : ℝ ↦ |unitKernel p t| * |t| ^ j := by
  have hi := (integrable_pow_mul_spectralKernel le_rfl (by norm_num : (0 : ℝ) < 2 / 3) j).abs
  refine (hi.mul_const (exp 1)).mono'
    ((continuous_unitKernel hp).abs.mul (continuous_id.abs.pow _)).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  exact (mul_le_mul_of_nonneg_right (abs_unitKernel_le hp t) (by positivity)).trans_eq
    (by ring)

theorem integrable_abs_balancedKernel_mul_pow (hp : 1 ≤ p) (hs : 0 < s) (j : ℕ) :
    Integrable fun t : ℝ ↦ |balancedKernel p s t| * |t| ^ j := by
  have hi := ((integrable_abs_unitKernel_mul_pow hp j).comp_mul_left' hs.ne').const_mul
    (s / s ^ j)
  refine hi.congr (.of_forall fun t ↦ ?_)
  dsimp only [balancedKernel]
  rw [abs_mul, abs_mul, abs_of_pos hs, mul_pow]
  field_simp

theorem integrable_balancedKernel (hp : 1 ≤ p) (hs : 0 < s) :
    Integrable (balancedKernel p s) := by
  refine (integrable_abs_balancedKernel_mul_pow hp hs 0).mono'
    (continuous_balancedKernel hp s).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  simp

end SpectralFilter

end

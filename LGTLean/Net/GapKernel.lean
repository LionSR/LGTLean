/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# A probability density whose Fourier transform vanishes beyond a gap

For `L > 0` the function `w_L(ξ) = (3 L / 2) sinc(π L ξ)⁴` on the real line is a probability density
with
```
∫ w_L(ξ) e^{2 π i ξ x} dξ = 0    for |x| ≥ 2 L,        ∫ 2 π |ξ| w_L(ξ) dξ ≤ √3 / L.
```
It is the square of the Fourier transform of the tent function `max(0, L - |x|)`, normalized; the
two statements are the convolution theorem and Fourier inversion. Averaging a unitary evolution
`e^{2 π i ξ N} X e^{-2 π i ξ N}` with the density `w_L` therefore removes the matrix elements of
`X` between eigenvalues of `N` at a distance at least `Δ = 2 L`, and the finite first moment
gives a solution of the commutator equation with the constant `2 √3 / Δ`
(`LGTLean.Net.GapAverage`).

The function `sinc⁴` is the kernel of Jackson in approximation theory; for its use, and that of
similar functions, in the commutator equation see Bhatia, *Matrix Analysis*, section VII.2, and
Hastings and Wen, arXiv:cond-mat/0503554. The least constant for this problem is `π / (2 Δ)`
(Sz.-Nagy), attained by a function that is not of this form.

This file is analysis on the real line and belongs in QICLean.

## Main definitions

* `LGT.GapKernel.weight` — the density `w_L`.

## Main results

* `LGT.GapKernel.fourier_tent` — the Fourier transform of the tent function.
* `LGT.GapKernel.integral_weight`, `LGT.GapKernel.integral_weight_mul_exp_eq_zero`,
  `LGT.GapKernel.integral_abs_mul_weight_le`.
-/

namespace LGT

namespace GapKernel

open MeasureTheory FourierTransform Convolution Set Function Real

variable {L : ℝ}

/-- The tent function `max(0, L - |x|)`. -/
noncomputable def tent (L x : ℝ) : ℂ := ((max 0 (L - |x|) : ℝ) : ℂ)

/-- The Fourier transform `(L sinc(π L ξ))²` of the tent function. -/
noncomputable def tentHat (L ξ : ℝ) : ℝ := (L * sinc (π * L * ξ)) ^ 2

/-- **The density** `w_L(ξ) = (3 L / 2) sinc(π L ξ)⁴`. -/
noncomputable def weight (L ξ : ℝ) : ℝ := 3 * L / 2 * sinc (π * L * ξ) ^ 4

theorem continuous_tent (L : ℝ) : Continuous (tent L) := by
  unfold tent
  fun_prop

theorem tent_of_le {x : ℝ} (h : L ≤ |x|) : tent L x = 0 := by
  rw [tent, max_eq_left (by linarith), Complex.ofReal_zero]

theorem hasCompactSupport_tent (L : ℝ) : HasCompactSupport (tent L) :=
  HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) fun x hx ↦ tent_of_le (by
    by_contra h
    exact hx (abs_le.mp (not_le.mp h).le))

theorem integrable_tent (L : ℝ) : Integrable (tent L) :=
  (continuous_tent L).integrable_of_hasCompactSupport (hasCompactSupport_tent L)

theorem integral_tent_mul (hL : 0 < L) {g : ℝ → ℂ} (hg : Continuous g) :
    ∫ x, tent L x * g x =
      (∫ x in (-L)..0, ((L : ℂ) + x) * g x) + ∫ x in (0 : ℝ)..L, ((L : ℂ) - x) * g x := by
  have hc : Continuous fun x ↦ tent L x * g x := (continuous_tent L).mul hg
  have h1 : ∫ x, tent L x * g x = ∫ x in (-L)..L, tent L x * g x := by
    refine (intervalIntegral.integral_eq_integral_of_support_subset fun x hx ↦ ?_).symm
    have h2 : |x| < L := by
      by_contra h
      exact hx (by simp [tent_of_le (not_lt.mp h)])
    exact ⟨(abs_lt.mp h2).1, (abs_lt.mp h2).2.le⟩
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-L) 0)
    (hc.intervalIntegrable 0 L)]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [tent]
    rw [abs_of_nonpos hx.2, max_eq_right (by linarith [hx.1])]
    push_cast
    ring
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hL.le] at hx
    simp only [tent]
    rw [abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2])]
    push_cast
    ring

/-- `∫ max(0, L - |x|) dx = L²`. -/
theorem integral_tent (hL : 0 < L) : ∫ x, tent L x = ((L ^ 2 : ℝ) : ℂ) := by
  have h := integral_tent_mul hL (g := fun _ ↦ 1) continuous_const
  simp only [mul_one] at h
  have h1 : ∫ x in (-L)..0, ((L : ℂ) + x) = ((∫ x in (-L)..0, (L + x) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp
  have h2 : ∫ x in (0 : ℝ)..L, ((L : ℂ) - x) = ((∫ x in (0 : ℝ)..L, (L - x) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp
  rw [h, h1, h2, ← Complex.ofReal_add, intervalIntegral.integral_add (by simp) (by simp),
    intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  congr 1
  ring

/-- **The Fourier transform of the tent function** is `(L sinc(π L ξ))²`. -/
theorem fourier_tent (hL : 0 < L) (ξ : ℝ) : 𝓕 (tent L) ξ = (tentHat L ξ : ℂ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [fourier_real_eq_integral_exp_smul]
    simp [tentHat, integral_tent hL]
  set a : ℂ := -(2 * π * ξ * Complex.I) with ha
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have ha0 : a ≠ 0 := by
    rw [ha, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hξ') Complex.I_ne_zero
  have hexp : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (a * x)) (a * Complex.exp (a * x)) x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) a x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
      simpa [mul_comm] using h1.cexp
  have hid : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x := fun x ↦
    Complex.ofRealCLM.hasDerivAt
  have h1 : ∫ x in (-L)..0, ((L : ℂ) + x) * Complex.exp (a * x) =
      (L / a - 1 / a ^ 2) + Complex.exp (-(a * L)) / a ^ 2 := by
    have hd : ∀ x : ℝ, HasDerivAt
        (fun x : ℝ ↦ (((L : ℂ) + x) / a - 1 / a ^ 2) * Complex.exp (a * x))
        (((L : ℂ) + x) * Complex.exp (a * x)) x := fun x ↦ by
      refine (((((hid x).const_add (L : ℂ)).div_const a).sub_const (1 / a ^ 2)).mul
        (hexp x)).congr_deriv ?_
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  have h2 : ∫ x in (0 : ℝ)..L, ((L : ℂ) - x) * Complex.exp (a * x) =
      Complex.exp (a * L) / a ^ 2 - (L / a + 1 / a ^ 2) := by
    have hd : ∀ x : ℝ, HasDerivAt
        (fun x : ℝ ↦ (((L : ℂ) - x) / a + 1 / a ^ 2) * Complex.exp (a * x))
        (((L : ℂ) - x) * Complex.exp (a * x)) x := fun x ↦ by
      refine (((((hid x).const_sub (L : ℂ)).div_const a).add_const (1 / a ^ 2)).mul
        (hexp x)).congr_deriv ?_
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  have h3 : 𝓕 (tent L) ξ = ∫ x, tent L x * Complex.exp (a * x) := by
    rw [fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, mul_comm (tent L x)]
    congr 2
    rw [ha]
    push_cast
    ring
  have hu : π * L * ξ ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hL.ne') hξ
  rw [h3, integral_tent_mul hL (by fun_prop), h1, h2, tentHat, sinc_of_ne_zero hu]
  have h4 : Complex.exp (a * L) + Complex.exp (-(a * L)) - 2 =
      -4 * Complex.sin (π * L * ξ) ^ 2 := by
    have e1 : a * L = -(2 * (π * L * ξ) * Complex.I) := by rw [ha]; ring
    have h5 := Complex.cos_sq' ((π : ℂ) * L * ξ)
    have h6 := Complex.cos_two_mul ((π : ℂ) * L * ξ)
    have h7 : Complex.exp (a * L) + Complex.exp (-(a * L)) =
        2 * Complex.cos (2 * (π * L * ξ)) := by
      rw [e1, Complex.cos, neg_neg, neg_mul]
      ring
    rw [h7, h6, h5]
    ring
  have h5 : a ^ 2 = -4 * (π * ξ) ^ 2 := by
    rw [ha, neg_sq, mul_pow, Complex.I_sq]
    ring
  calc _ = (Complex.exp (a * L) + Complex.exp (-(a * L)) - 2) / a ^ 2 := by ring
    _ = _ := by
        have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
        rw [h4, h5]
        push_cast
        field_simp

theorem mul_sinc (u : ℝ) : u * sinc u = sin u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [sinc_of_ne_zero hu, mul_div_cancel₀ _ hu]

theorem sinc_two_mul (u : ℝ) : sinc (2 * u) = sinc u * cos u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [sinc_of_ne_zero hu, sinc_of_ne_zero (mul_ne_zero two_ne_zero hu), sin_two_mul]
    field_simp

/-- `sinc²(c ξ) ≤ (1 + c⁻²) / (1 + ξ²)`. -/
theorem sinc_sq_le {c : ℝ} (hc : c ≠ 0) (ξ : ℝ) :
    sinc (c * ξ) ^ 2 ≤ (1 + (c ^ 2)⁻¹) * (1 + ξ ^ 2)⁻¹ := by
  have hc2 : 0 < c ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : sinc (c * ξ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one _)
  have h2 : c ^ 2 * (ξ ^ 2 * sinc (c * ξ) ^ 2) = sin (c * ξ) ^ 2 := by
    rw [← mul_sinc]
    ring
  have h3 : ξ ^ 2 * sinc (c * ξ) ^ 2 ≤ (c ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ hc2, mul_comm, h2]
    exact sin_sq_le_one _
  nlinarith

theorem continuous_tentHat (L : ℝ) : Continuous (tentHat L) :=
  (continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id))).pow 2

theorem tentHat_nonneg (L ξ : ℝ) : 0 ≤ tentHat L ξ := sq_nonneg _

theorem integrable_tentHat (hL : 0 < L) : Integrable (tentHat L) := by
  have hc : π * L ≠ 0 := mul_ne_zero Real.pi_ne_zero hL.ne'
  refine ((integrable_inv_one_add_sq.const_mul (1 + ((π * L) ^ 2)⁻¹)).const_mul (L ^ 2)).mono'
    (continuous_tentHat L).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (tentHat_nonneg L ξ), tentHat, mul_pow]
  exact mul_le_mul_of_nonneg_left (sinc_sq_le hc ξ) (sq_nonneg L)

/-- `∫ (L sinc(π L ξ))² dξ = L`. -/
theorem integral_tentHat (hL : 0 < L) : ∫ ξ, tentHat L ξ = L := by
  have hF : 𝓕 (tent L) = fun ξ ↦ (tentHat L ξ : ℂ) := funext (fourier_tent hL)
  have h := congrFun ((continuous_tent L).fourierInv_fourier_eq (integrable_tent L)
    (by rw [hF]; exact (integrable_tentHat hL).ofReal)) 0
  rw [fourierInv_eq', hF] at h
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, integral_complex_ofReal, tent, abs_zero, sub_zero, max_eq_right hL.le] at h
  exact_mod_cast h

/-- `∫ (L sinc(π L ξ))² sin²(π L ξ) dξ = L / 2`. -/
theorem integral_tentHat_mul_sin_sq (hL : 0 < L) :
    Integrable (fun ξ ↦ tentHat L ξ * sin (π * L * ξ) ^ 2) ∧
      ∫ ξ, tentHat L ξ * sin (π * L * ξ) ^ 2 = L / 2 := by
  have h2L : 0 < 2 * L := by positivity
  have h : (fun ξ ↦ tentHat L ξ * sin (π * L * ξ) ^ 2) =
      fun ξ ↦ tentHat L ξ - 1 / 4 * tentHat (2 * L) ξ := by
    funext ξ
    have e : π * (2 * L) * ξ = 2 * (π * L * ξ) := by ring
    rw [sin_sq, tentHat, tentHat, e, sinc_two_mul]
    ring
  have hi := (integrable_tentHat h2L).const_mul (1 / 4)
  rw [h]
  refine ⟨(integrable_tentHat hL).sub hi, ?_⟩
  rw [integral_sub (integrable_tentHat hL) hi, integral_const_mul, integral_tentHat hL,
    integral_tentHat h2L]
  ring

/-! ### The convolution of two tent functions -/

/-- The convolution of the tent function with itself. -/
noncomputable def tentConv (L : ℝ) : ℝ → ℂ := tent L ⋆[ContinuousLinearMap.mul ℂ ℂ] tent L

theorem tentConv_of_le {x : ℝ} (hx : 2 * L ≤ |x|) : tentConv L x = 0 := by
  rw [tentConv, convolution_mul]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  change tent L t * tent L (x - t) = 0
  rcases le_or_gt L |t| with h | h
  · rw [tent_of_le h, zero_mul]
  · have h1 : L ≤ |x - t| := by
      have := abs_sub_abs_le_abs_sub x t
      linarith
    rw [tent_of_le h1, mul_zero]

theorem tentConv_zero (hL : 0 < L) : tentConv L 0 = ((2 * L ^ 3 / 3 : ℝ) : ℂ) := by
  rw [tentConv, convolution_mul]
  have h0 : ∀ t, tent L t * tent L (0 - t) = tent L t * tent L t := fun t ↦ by
    simp [tent]
  simp only [h0]
  rw [integral_tent_mul hL (continuous_tent L)]
  have h1 : ∫ x in (-L)..0, ((L : ℂ) + x) * tent L x =
      ((∫ x in (-L)..0, (L + x) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [tent]
    rw [abs_of_nonpos hx.2, max_eq_right (by linarith [hx.1])]
    push_cast
    ring
  have h2 : ∫ x in (0 : ℝ)..L, ((L : ℂ) - x) * tent L x =
      ((∫ x in (0 : ℝ)..L, (L - x) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hL.le] at hx
    simp only [tent]
    rw [abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2])]
    push_cast
    ring
  rw [h1, h2, ← Complex.ofReal_add,
    intervalIntegral.integral_comp_add_left (fun x ↦ x ^ 2) L,
    intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ 2) L]
  simp only [integral_pow]
  congr 1
  norm_num
  ring

theorem weight_eq (hL : 0 < L) (ξ : ℝ) : weight L ξ = (2 * L ^ 3 / 3)⁻¹ * tentHat L ξ ^ 2 := by
  rw [weight, tentHat]
  field_simp

theorem weight_nonneg (hL : 0 < L) (ξ : ℝ) : 0 ≤ weight L ξ := by
  rw [weight_eq hL]
  positivity

theorem continuous_weight (L : ℝ) : Continuous (weight L) :=
  continuous_const.mul ((continuous_sinc.comp (continuous_const.mul continuous_id)).pow 4)

theorem integrable_tentHat_sq (hL : 0 < L) : Integrable fun ξ ↦ tentHat L ξ ^ 2 := by
  refine ((integrable_tentHat hL).const_mul (L ^ 2)).mono'
    ((continuous_tentHat L).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have h1 : tentHat L ξ ≤ L ^ 2 := by
    rw [tentHat, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg L)
      ((sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one _))
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right h1 (tentHat_nonneg L ξ)

theorem integrable_weight (hL : 0 < L) : Integrable (weight L) := by
  simp only [funext (weight_eq hL)]
  exact (integrable_tentHat_sq hL).const_mul _

/-- **The transform of the density** is the normalized convolution of two tent functions. -/
theorem integral_weight_mul_exp (hL : 0 < L) (x : ℝ) :
    ∫ ξ, (weight L ξ : ℂ) * Complex.exp ((2 * π * ξ * x : ℝ) * Complex.I) =
      ((2 * L ^ 3 / 3 : ℝ) : ℂ)⁻¹ * tentConv L x := by
  have hF : 𝓕 (tentConv L) = fun ξ ↦ ((tentHat L ξ ^ 2 : ℝ) : ℂ) := funext fun ξ ↦ by
    rw [tentConv, Real.fourier_mul_convolution_eq (integrable_tent L) (integrable_tent L),
      fourier_tent hL]
    push_cast
    ring
  have hc : Continuous (tentConv L) :=
    (hasCompactSupport_tent L).continuous_convolution_right _
      (integrable_tent L).locallyIntegrable (continuous_tent L)
  have hi : Integrable (tentConv L) := (integrable_tent L).integrable_convolution _
    (integrable_tent L)
  have h := congrFun (hc.fourierInv_fourier_eq hi
    (by rw [hF]; exact (integrable_tentHat_sq hL).ofReal)) x
  rw [fourierInv_eq', hF] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hin : inner ℝ ξ x = ξ * x := by simp [mul_comm]
  simp only [weight_eq hL, smul_eq_mul, hin]
  push_cast
  rw [show (2 * π * (ξ * x) : ℂ) = 2 * π * ξ * x by ring]
  ring

/-- `w_L` is a probability density. -/
theorem integral_weight (hL : 0 < L) : ∫ ξ, weight L ξ = 1 := by
  have h := integral_weight_mul_exp hL 0
  have h0 : ((2 * L ^ 3 / 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [tentConv_zero hL, inv_mul_cancel₀ h0] at h
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    integral_complex_ofReal] at h
  exact_mod_cast h

/-- **The transform of the density vanishes beyond the gap**: `∫ w_L(ξ) e^{2 π i ξ x} dξ = 0` for
`|x| ≥ 2 L`. -/
theorem integral_weight_mul_exp_eq_zero (hL : 0 < L) {x : ℝ} (hx : 2 * L ≤ |x|) :
    ∫ ξ, (weight L ξ : ℂ) * Complex.exp ((2 * π * ξ * x : ℝ) * Complex.I) = 0 := by
  rw [integral_weight_mul_exp hL, tentConv_of_le hx, mul_zero]

/-- The second moment `∫ ξ² w_L(ξ) dξ = 3 / (4 π² L²)`. -/
theorem integral_sq_mul_weight (hL : 0 < L) :
    Integrable (fun ξ ↦ ξ ^ 2 * weight L ξ) ∧
      ∫ ξ, ξ ^ 2 * weight L ξ = 3 / (4 * π ^ 2 * L ^ 2) := by
  have h : (fun ξ ↦ ξ ^ 2 * weight L ξ) =
      fun ξ ↦ 3 / (2 * π ^ 2 * L ^ 3) * (tentHat L ξ * sin (π * L * ξ) ^ 2) := by
    funext ξ
    have hπ := Real.pi_ne_zero
    rw [← mul_sinc, tentHat, weight]
    field_simp
  obtain ⟨h1, h2⟩ := integral_tentHat_mul_sin_sq hL
  rw [h]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2]
  have hπ := Real.pi_ne_zero
  field_simp
  ring

/-- **The first moment**: `∫ 2 π |ξ| w_L(ξ) dξ ≤ √3 / L`. -/
theorem integral_abs_mul_weight_le (hL : 0 < L) :
    Integrable (fun ξ ↦ 2 * π * |ξ| * weight L ξ) ∧
      ∫ ξ, 2 * π * |ξ| * weight L ξ ≤ √3 / L := by
  obtain ⟨h1, h2⟩ := integral_sq_mul_weight hL
  have hπ := Real.pi_pos
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set g : ℝ → ℝ := fun ξ ↦ 2 * π ^ 2 * L / √3 * (ξ ^ 2 * weight L ξ) + √3 / (2 * L) * weight L ξ
    with hg
  have hgi : Integrable g := (h1.const_mul _).add ((integrable_weight hL).const_mul _)
  have hle : ∀ ξ, 2 * π * |ξ| * weight L ξ ≤ g ξ := fun ξ ↦ by
    have h4 : 2 * π * |ξ| ≤ 2 * π ^ 2 * L / √3 * ξ ^ 2 + √3 / (2 * L) := by
      have h5 : 2 * π ^ 2 * L / √3 * ξ ^ 2 + √3 / (2 * L) - 2 * π * |ξ| =
          (2 * π * L * |ξ| - √3) ^ 2 / (2 * L * √3) := by
        rw [← sq_abs ξ]
        field_simp
        ring
      have h6 : 0 ≤ (2 * π * L * |ξ| - √3) ^ 2 / (2 * L * √3) := by positivity
      linarith
    calc _ ≤ (2 * π ^ 2 * L / √3 * ξ ^ 2 + √3 / (2 * L)) * weight L ξ :=
          mul_le_mul_of_nonneg_right h4 (weight_nonneg hL ξ)
      _ = g ξ := by rw [hg]; ring
  have hi : Integrable (fun ξ ↦ 2 * π * |ξ| * weight L ξ) := by
    refine hgi.mono' (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · exact (continuous_const.mul continuous_abs).mul (continuous_weight L)
    · have h4 := weight_nonneg hL ξ
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle ξ
  refine ⟨hi, (integral_mono hi hgi hle).trans_eq ?_⟩
  rw [hg, integral_add (h1.const_mul _) ((integrable_weight hL).const_mul _), integral_const_mul,
    integral_const_mul, h2, integral_weight hL]
  field_simp
  rw [h3']
  ring

end GapKernel

end LGT

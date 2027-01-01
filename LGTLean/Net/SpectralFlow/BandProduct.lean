/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.FilterRate

/-!
# Products of two band-limited filters

For a transport with bandwidth `s`, spend two thirds of the bandwidth on a fixed filter
of order one. Spend the remaining third on a tunable filter of order `p`. The product in
time has the required bandwidth by convolution. The *relative* mass estimate below is
what prevents the normalization from spoiling the bounded short-time moments.

This uses the Fourier convention of QICLean's `SpectralFilter`. It belongs there once
the spectral flow interface is settled.
-/

open MeasureTheory Real

noncomputable section

namespace SpectralFilter

variable {p : ℕ} {s u w x : ℝ}

theorem integrable_spectralCutoff (hp : 1 ≤ p) (hs : 0 < s) :
    Integrable (spectralCutoff p s) :=
  (continuous_spectralCutoff hp hs).integrable_of_hasCompactSupport
    (hasCompactSupport_spectralCutoff ..)

/-- Fourier transform of a product of two kernels, with normalization `1/(2π)`. -/
theorem integral_kernel_product_mul_exp {q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : 0 < u) (hw : 0 < w) (x : ℝ) :
    (∫ t : ℝ, ((spectralKernel q u t * spectralKernel p w t : ℝ) : ℂ) *
      Complex.exp (t * x * Complex.I)) =
    ((2 * π : ℂ)⁻¹ * ((∫ y : ℝ, spectralCutoff p w y * spectralCutoff q u (x - y) : ℝ) : ℂ)) := by
  let f := fun (t y : ℝ) ↦ (spectralCutoff p w y : ℂ) *
    ((spectralKernel q u t : ℂ) * Complex.exp (t * ((x - y : ℝ) : ℂ) * Complex.I))
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine ((integrable_spectralKernel hq hu).norm.mul_prod
      (integrable_spectralCutoff hp hw).norm).mono' ?_ (.of_forall fun z ↦ ?_)
    · have h1 := (continuous_spectralCutoff hp hw).comp
        (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      have h2 := (continuous_spectralKernel hq hu).comp
        (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
      exact ((Complex.continuous_ofReal.comp h1).mul
        ((Complex.continuous_ofReal.comp h2).mul (by fun_prop))).aestronglyMeasurable
    · simp only [Function.uncurry, f, norm_mul, Complex.norm_real, ← Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_of_eq (mul_comm ..)
  have h1 (t : ℝ) :
      ((spectralKernel q u t * spectralKernel p w t : ℝ) : ℂ) *
        Complex.exp (t * x * Complex.I) = (2 * π : ℂ)⁻¹ * ∫ y : ℝ, f t y := by
    rw [Complex.ofReal_mul, spectralKernel_eq_integral_exp hp hw,
      ← mul_assoc, ← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
    congr 1
    funext y
    dsimp only [f]
    rw [Complex.ofReal_sub, mul_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, neg_mul]
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_integral_swap hi, ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [f]
  rw [integral_const_mul, integral_spectralKernel_mul_exp hq hu, Complex.ofReal_mul]

/-- Value at zero of the Fourier transform of the product. -/
def bandMass (p : ℕ) (s : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ y : ℝ, spectralCutoff p (s / 3) y * spectralCutoff 1 (2 * s / 3) (-y)

/-- The unnormalized time filter. -/
def bandProduct (p : ℕ) (s t : ℝ) : ℝ :=
  spectralKernel 1 (2 * s / 3) t * spectralKernel p (s / 3) t

theorem integral_bandProduct (hp : 1 ≤ p) (hs : 0 < s) :
    ∫ t, bandProduct p s t = bandMass p s := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [bandProduct, bandMass, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one, zero_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using
    integral_kernel_product_mul_exp hp le_rfl (by positivity : 0 < 2 * s / 3)
      (by positivity : 0 < s / 3) 0

theorem integral_bandProduct_mul_exp_eq_zero (hp : 1 ≤ p) (hs : 0 < s) (hx : s ≤ |x|) :
    (∫ t : ℝ, (bandProduct p s t : ℂ) * Complex.exp (t * x * Complex.I)) = 0 := by
  unfold bandProduct
  rw [integral_kernel_product_mul_exp hp le_rfl (by positivity) (by positivity)]
  have h (y : ℝ) : spectralCutoff p (s / 3) y * spectralCutoff 1 (2 * s / 3) (x - y) = 0 := by
    rcases le_total (s / 3) |y| with h | h
    · rw [spectralCutoff_eq_zero_of_le_abs _ h, zero_mul]
    · have : 2 * s / 3 ≤ |x - y| := by linarith [abs_sub_abs_le_abs_sub x y]
      rw [spectralCutoff_eq_zero_of_le_abs _ this, mul_zero]
  simp [h]

end SpectralFilter

end

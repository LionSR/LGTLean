/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.FilterRate

/-!
# The product of two band-limited filters

Let `χ_{p,s} = spectralCutoff p s` be the smooth cutoff of Gevrey type, supported in `[-s, s]`, and
let `f_{p,s} = spectralKernel p s` be its Fourier transform,
`f_{p,s}(t) = (2 π)⁻¹ ∫ χ_{p,s}(y) cos (t y) dy`. This file studies the function

    bandProduct p s t = f_{1, 2s/3}(t) f_{p, s/3}(t).

By the convolution theorem its Fourier transform is `(2 π)⁻¹ χ_{p, s/3} ⋆ χ_{1, 2s/3}`, which
vanishes outside `(-s, s)`. Its value at zero is `bandMass p s`, the normalization constant. The
first factor does not depend on `p` and controls the moments uniformly in `p`, and the second one
has the decay with the exponent `p / (p + 1)`.

## Main definitions

* `SpectralFilter.bandProduct`: the product of the two kernels.
* `SpectralFilter.bandMass`: its integral.

## Main results

* `SpectralFilter.integral_kernel_product_mul_exp`: the Fourier transform of a product of two
  kernels is the convolution of the cutoffs.
* `SpectralFilter.integral_bandProduct`: the integral is `bandMass p s`.
* `SpectralFilter.integral_bandProduct_mul_exp_eq_zero`: the Fourier transform vanishes at `x` if
  `|x| ≥ s`.
-/

open MeasureTheory Real

noncomputable section

namespace SpectralFilter

variable {p : ℕ} {s u w x : ℝ}

theorem integrable_spectralCutoff (hp : 1 ≤ p) (hs : 0 < s) :
    Integrable (spectralCutoff p s) :=
  (continuous_spectralCutoff hp hs).integrable_of_hasCompactSupport
    (hasCompactSupport_spectralCutoff ..)

/-- For `p, q ≥ 1` and `u, w > 0`,
`∫ f_{q,u}(t) f_{p,w}(t) e^{i t x} dt = (2 π)⁻¹ ∫ χ_{p,w}(y) χ_{q,u}(x - y) dy`. -/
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

/-- The number `(2 π)⁻¹ ∫ χ_{p, s/3}(y) χ_{1, 2s/3}(-y) dy`, the value at zero of the Fourier
transform of `bandProduct p s`. -/
def bandMass (p : ℕ) (s : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ y : ℝ, spectralCutoff p (s / 3) y * spectralCutoff 1 (2 * s / 3) (-y)

/-- The product `f_{1, 2s/3}(t) f_{p, s/3}(t)` of two kernels, before normalization. -/
def bandProduct (p : ℕ) (s t : ℝ) : ℝ :=
  spectralKernel 1 (2 * s / 3) t * spectralKernel p (s / 3) t

/-- The integral of `bandProduct p s` is `bandMass p s`, for `p ≥ 1` and `s > 0`. -/
theorem integral_bandProduct (hp : 1 ≤ p) (hs : 0 < s) :
    ∫ t, bandProduct p s t = bandMass p s := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [bandProduct, bandMass, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one, zero_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using
    integral_kernel_product_mul_exp hp le_rfl (by positivity : 0 < 2 * s / 3)
      (by positivity : 0 < s / 3) 0

/-- For `p ≥ 1` and `s > 0`, the Fourier transform of `bandProduct p s` vanishes at every `x` with
`|x| ≥ s`. -/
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

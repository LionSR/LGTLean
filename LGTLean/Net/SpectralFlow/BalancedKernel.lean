/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BandMass

/-!
# A normalized band-limited kernel with moments bounded uniformly in the index

The product filter `bandProduct p s` is the product of two kernels: one of index one, which does not
depend on `p`, and one of index `p`, whose decay has the exponent `p / (p + 1)`. Its Fourier
transform is supported in `[-s, s]` and its integral is `bandMass p s > 0`. We normalize it at unit
bandwidth and rescale:

    unitKernel p t = bandProduct p 1 t / bandMass p 1,
    balancedKernel p s t = s · unitKernel p (s t).

For `p ≥ 1` and `s > 0` the function `w = balancedKernel p s` satisfies `∫ w = 1` and
`∫ w(t) e^{i t x} dt = 0` for `|x| ≥ s`. It is dominated by a function independent of `p`, since
`|unitKernel p t| ≤ e |spectralKernel 1 (2 / 3) t|`. Hence all absolute moments of `w` are finite
and bounded uniformly in `p`.

## Main definitions

* `SpectralFilter.unitKernel`, `SpectralFilter.balancedKernel`.

## Main results

* `SpectralFilter.integral_balancedKernel`: the integral is one.
* `SpectralFilter.integral_balancedKernel_mul_exp_eq_zero`: the Fourier transform vanishes outside
  `(-s, s)`.
* `SpectralFilter.abs_unitKernel_le`: the bound uniform in `p`.
-/

open MeasureTheory Real

noncomputable section

namespace SpectralFilter

variable {p : ℕ} {s x : ℝ}

/-- The product filter of bandwidth one, divided by its integral. -/
def unitKernel (p : ℕ) (t : ℝ) : ℝ :=
  bandProduct p 1 t / bandMass p 1

/-- The normalized product filter of bandwidth `s`, `t ↦ s · unitKernel p (s t)`. -/
def balancedKernel (p : ℕ) (s t : ℝ) : ℝ :=
  s * unitKernel p (s * t)

theorem continuous_unitKernel (hp : 1 ≤ p) : Continuous (unitKernel p) :=
  ((continuous_spectralKernel le_rfl (by norm_num : (0 : ℝ) < 2 * 1 / 3)).mul
    (continuous_spectralKernel hp (by norm_num : (0 : ℝ) < 1 / 3))).div_const _

theorem continuous_balancedKernel (hp : 1 ≤ p) (s : ℝ) : Continuous (balancedKernel p s) :=
  continuous_const.mul ((continuous_unitKernel hp).comp (continuous_const.mul continuous_id))

/-- The kernel has integral one, for `p ≥ 1` and `s > 0`. -/
theorem integral_balancedKernel (hp : 1 ≤ p) (hs : 0 < s) :
    ∫ t, balancedKernel p s t = 1 := by
  unfold balancedKernel
  rw [integral_const_mul, Measure.integral_comp_mul_left (unitKernel p),
    abs_inv, abs_of_pos hs, smul_eq_mul]
  unfold unitKernel
  rw [integral_div, integral_bandProduct hp one_pos, div_self (bandMass_pos hp one_pos).ne']
  field_simp

/-- For `p ≥ 1` and `s > 0`, the Fourier transform of the kernel of bandwidth `s` vanishes at every
`x` with `|x| ≥ s`. -/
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

/-- The factor of index `p` of the normalized product satisfies `|f_{p, 1/3}(t)| / bandMass p 1 ≤ e`
for all `p ≥ 1` and all `t`. -/
theorem abs_ratio_le (hp : 1 ≤ p) (t : ℝ) :
    |spectralKernel p (1 / 3) t| / bandMass p 1 ≤ exp 1 := by
  rw [div_le_iff₀ (bandMass_pos hp one_pos), ← inv_mul_le_iff₀ (Real.exp_pos _),
    ← Real.exp_neg]
  exact (mul_le_mul_of_nonneg_left (abs_spectralKernel_le_zero_time hp
    (by norm_num) t) (Real.exp_pos _).le).trans (kernel_zero_le_bandMass hp one_pos)

/-- For all `p ≥ 1`, `|unitKernel p t| ≤ e |spectralKernel 1 (2 / 3) t|`, a bound that does not
depend on `p`. -/
theorem abs_unitKernel_le (hp : 1 ≤ p) (t : ℝ) :
    |unitKernel p t| ≤ |spectralKernel 1 (2 / 3) t| * exp 1 := by
  rw [unitKernel, bandProduct, mul_one, abs_div, abs_mul, abs_of_pos (bandMass_pos hp one_pos),
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_ratio_le hp t) (abs_nonneg _)

/-- For `p ≥ 1`, all absolute moments of the kernel of unit bandwidth are finite. -/
theorem integrable_abs_unitKernel_mul_pow (hp : 1 ≤ p) (j : ℕ) :
    Integrable fun t : ℝ ↦ |unitKernel p t| * |t| ^ j := by
  have hi := (integrable_pow_mul_spectralKernel le_rfl (by norm_num : (0 : ℝ) < 2 / 3) j).abs
  refine (hi.mul_const (exp 1)).mono'
    ((continuous_unitKernel hp).abs.mul (continuous_id.abs.pow _)).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  exact (mul_le_mul_of_nonneg_right (abs_unitKernel_le hp t) (by positivity)).trans_eq
    (by ring)

/-- For `p ≥ 1`, all absolute moments of the kernel of bandwidth `s > 0` are finite. -/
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

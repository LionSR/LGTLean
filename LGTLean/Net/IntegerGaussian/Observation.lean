/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Offset
import LGTLean.Net.IntegerGaussian.Affinity

/-!
# The characteristic function of a displaced integer Gaussian

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite, and let
`offset A f k = exp (-π (k-f)·A(k-f))` be the Gaussian weight on `ℤ^ι` centred at the real vector
`f`. We bound its characteristic function uniformly in `f`: for every `y` in the torus `(ℝ/ℤ)^ι`,

`|∑_k offset A f k · exp (2πi k·y)| ≤ (∑_k offset A f k) · affinity (wrapped A) (2y)`.

Here `wrapped A` is the density on the torus of the real Gaussian with covariance `A/(2π)`, and
`affinity p z = ∫ p(x)^{1/2} p(x + z)^{1/2} dx`.

Let `v` be the Fourier series whose coefficients are the square roots of `offset A f k`. The
product of the coefficients at `k - 2l` and `k` is `offset A f (k - l) · exp (-π l·Al)`. Hence the
sum over `k` of these products is proportional to `exp (-π l·Al)`, with a factor independent of
`l`, and the image of `|v|²` under `x ↦ 2x` is a multiple of `wrapped A`, whatever `f` is. The
bound follows from `ManyBody.IntegerGaussian.HasDoubledDensity.le_affinity`.

By Poisson summation this is also a bound for the sum `∑_k offset A f k · exp (2πi k·α)` relative
to its value at `f = 0`.

## Main results

* `ManyBody.IntegerGaussian.doubled_gaussian`: the image of `|v|²` under doubling.
* `ManyBody.IntegerGaussian.offset_character_le`: the bound displayed above.
* `ManyBody.IntegerGaussian.mode_affinity`: the bound relative to zero displacement.
-/

open MeasureTheory UnitAddTorus Matrix ManyBody.GaussianSum
open scoped Real ComplexConjugate

noncomputable section
namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- The positive square root `exp (-π/2 (k-f)·A(k-f))` of the weight `offset A f k`. -/
def rootWeight (A : Matrix ι ι ℝ) (f : ι → ℝ) (k : ι → ℤ) : ℂ :=
  ↑(offset ((1 / 2 : ℝ) • A) f k)

theorem summable_rootWeight (hA : A.PosDef) (f : ι → ℝ) :
    Summable (rootWeight A f) :=
  Complex.summable_ofReal.mpr
    (summable_offset (hA.smul (by norm_num : (0 : ℝ) < 1 / 2)) f)

/-- `rootWeight A f (k - 2l) · rootWeight A f k = offset A f (k - l) · exp (-π l·Al)`. -/
theorem even_rootWeight (A : Matrix ι ι ℝ) (f : ι → ℝ) (l k : ι → ℤ) :
    rootWeight A f (k - (l + l)) * conj (rootWeight A f k) =
        ↑(offset A f (k - l) * wt A l) := by
  simp only [rootWeight, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj,
    offset, wt, ← Real.exp_add]
  have h₁ : embed (k - (l + l)) - f = (embed (k - l) - f) - embed l := by
    ext i
    simp [embed]
    ring
  have h₂ : embed k - f = (embed (k - l) - f) + embed l := by
    ext i
    simp [embed]
    ring
  rw [h₁, h₂]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mulVec_sub, Matrix.mulVec_add,
    sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add]
  ring_nf

/-- Let `v` be the Fourier series with coefficients `rootWeight A f`. The image of `|v(x)|² dx`
under `x ↦ 2x` has the density `(∑_k offset A f k) · wrapped A`. -/
theorem doubled_gaussian (hA : A.PosDef) (f : ι → ℝ) :
    HasDoubledDensity (amplitude (rootWeight A f)) (wrapped A) (∑' k, offset A f k) := by
  apply hasDensity_of_even (summable_rootWeight hA _) (summable_wt hA) _ (wrapped_real hA)
  intro l
  simp only [even_rootWeight, ← Complex.ofReal_tsum, tsum_mul_right]
  rw [show (∑' k, offset A f (k - l)) = ∑' k, offset A f k from
    (Equiv.subRight l).tsum_eq (offset A f), Complex.ofReal_mul]

/-- For every real displacement `f` and every `y` in the torus, `|∑_k offset A f k · exp (2πi
k·y)| ≤ (∑_k offset A f k) · affinity (wrapped A) (2y)`. -/
theorem offset_character_le (hA : A.PosDef) (f : ι → ℝ) (y : UnitAddTorus ι) :
    ‖(∑' k, (offset A f k : ℂ) * mFourier k y)‖ ≤
      (∑' k, offset A f k) * affinity (wrapped A) (y + y) := by
  have h := (doubled_gaussian hA f).le_affinity (wrapped_continuous A) (wrapped_pos hA) y
  rw [integral_translate_amplitude (summable_rootWeight hA _)] at h
  have he (k : ι → ℤ) :
      rootWeight A f k * mFourier k y * conj (rootWeight A f k) =
        (offset A f k : ℂ) * mFourier k y := by
    have e := even_rootWeight A f 0 k
    have hw : wt A 0 = 1 := by
      rw [wt, show embed (0 : ι → ℤ) = 0 by ext i; simp [embed]]
      simp
    simp only [add_zero, sub_zero, hw, mul_one] at e
    rw [mul_right_comm, e]
  simp_rw [he] at h
  exact h

/-- For real vectors `f` and `α`, `|∑_k offset A f k · exp (2πi k·α)|` is at most the sum at
`f = 0`, which is real and positive by the Poisson formula, multiplied by
`affinity (wrapped A⁻¹) (2f)`. -/
theorem mode_affinity [DecidableEq ι] (hA : A.PosDef) (f α : ι → ℝ) :
    ‖(∑' k, (offset A f k : ℂ) * mode α k)‖ ≤
      (∑' k, (wt A k : ℂ) * mode α k).re *
        affinity (wrapped A⁻¹) (reduce f + reduce f) := by
  have hd : 0 < (√A.det)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hA.det_pos)
  rw [poisson_mode hA, poisson_center hA, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, Complex.ofReal_re, mul_assoc (√A.det)⁻¹]
  have hu : ‖Complex.exp (2 * π * Complex.I * ↑(α ⬝ᵥ f))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [hu, one_mul]
  exact mul_le_mul_of_nonneg_left (offset_character_le hA.inv (-α) (reduce f)) hd.le

end ManyBody.IntegerGaussian

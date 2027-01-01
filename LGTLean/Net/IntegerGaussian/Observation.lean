/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Offset
import LGTLean.Net.IntegerGaussian.Affinity

/-!
# Removing a displacement by doubling a circle observation

A real displacement of the lattice may be arbitrary. The doubled squared
amplitude has exactly the law of the unshifted wrapped real Gaussian,
up to normalization.
-/

open MeasureTheory UnitAddTorus Matrix ManyBody.GaussianSum
open scoped Real ComplexConjugate

noncomputable section
namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- The nonnegative square root of the displaced weight. -/
def rootWeight (A : Matrix ι ι ℝ) (f : ι → ℝ) (k : ι → ℤ) : ℂ :=
  ↑(offset ((1 / 2 : ℝ) • A) f k)

theorem summable_rootWeight (hA : A.PosDef) (f : ι → ℝ) :
    Summable (rootWeight A f) :=
  Complex.summable_ofReal.mpr
    (summable_offset (hA.smul (by norm_num : (0 : ℝ) < 1 / 2)) f)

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

theorem doubled_gaussian (hA : A.PosDef) (f : ι → ℝ) :
    HasDoubledDensity (amplitude (rootWeight A f)) (wrapped A) (∑' k, offset A f k) := by
  apply hasDensity_of_even (summable_rootWeight hA _) (summable_wt hA) _ (wrapped_real hA)
  intro l
  simp only [even_rootWeight, ← Complex.ofReal_tsum, tsum_mul_right]
  rw [show (∑' k, offset A f (k - l)) = ∑' k, offset A f k from
    (Equiv.subRight l).tsum_eq (offset A f), Complex.ofReal_mul]

/-- A bound for the characteristic function of an integer Gaussian
with arbitrary displacement, uniform in that displacement. -/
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

/-- The testing bound for a single Fourier character.
The zero-displacement sum is
real and positive by the Poisson formula. -/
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

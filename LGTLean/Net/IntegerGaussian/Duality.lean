/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PoissonMoments

/-!
# The integer Gaussian and the duality of its second moments

Let `ι` be a finite set and `A` a positive definite real matrix on `ℝ^ι`, called the precision.
The integer Gaussian is the probability law on `ℤ^ι` proportional to `wt A x = exp (-π x·Ax)`, and
`mass A = ∑_x wt A x` is its normalizing constant. The function `embed` regards an integer vector
as a real one. For `v : ℝ^ι` the second moment of the linear function `x ↦ x·v` is

`moment A v = (∑_x (x·v)² wt A x) / mass A`.

With the factor `π` in the exponent, Poisson summation exchanges the precisions `A` and `A⁻¹`, and
the result of this file is

`moment A v = v·A⁻¹v / (2π) - moment A⁻¹ (A⁻¹ v)`:

the variance is that of the real Gaussian with the same precision, minus a variance of the integer
Gaussian with the inverse precision. It is the real form of the complex formula
`ManyBody.GaussianSum.IsGaussian.tsum_second_moment` at the source `z = 0`, where the series have
the terms `wave A 0 x = exp (-π x·Ax)` and `dual A 0 x = exp (-π x·A⁻¹x)`.

On graph Laplacians it recovers the covariance subtraction in Garban and Sepúlveda,
arXiv:2012.01400v3, Proposition 5.7, (5.11).

## Main definitions

* `ManyBody.IntegerGaussian.wt`, `ManyBody.IntegerGaussian.mass`: the weight and its sum.
* `ManyBody.IntegerGaussian.moment`: the second moment of a linear function.

## Main results

* `ManyBody.IntegerGaussian.dual_identity`: the duality of the second moments.
-/

open Matrix ManyBody.GaussianSum
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- An integer vector `x : ι → ℤ`, regarded as a real vector. -/
def embed (x : ι → ℤ) : ι → ℝ := fun i ↦ x i

/-- The unnormalized weight `exp (-π x·Ax)` of the integer vector `x`. -/
def wt (A : Matrix ι ι ℝ) (x : ι → ℤ) : ℝ :=
  Real.exp (-π * (embed x ⬝ᵥ A *ᵥ embed x))

/-- The normalizing constant `∑_x exp (-π x·Ax)`, summed over all integer vectors. -/
def mass (A : Matrix ι ι ℝ) : ℝ := ∑' x, wt A x

/-- The second moment `(∑_x (x·v)² wt A x) / mass A` of the linear function `x ↦ x·v` under the
integer Gaussian of precision `A`. -/
def moment (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  (∑' x, (embed x ⬝ᵥ v) ^ 2 * wt A x) / mass A

theorem wt_pos (A : Matrix ι ι ℝ) (x : ι → ℤ) : 0 < wt A x :=
  Real.exp_pos _

theorem wave_zero (A : Matrix ι ι ℝ) (x : ι → ℤ) :
    wave (A.map ((↑) : ℝ → ℂ)) 0 x = ↑(wt A x) := by
  simp [wave, dotProduct, mulVec, intVec, wt, embed]

/-- For positive definite `A` the series `∑_x wt A x exp (C ∑_i |x_i|)` converges for every real
`C`. -/
theorem summable_wt_exp (hA : A.PosDef) (C : ℝ) :
    Summable fun x ↦ wt A x * Real.exp (C * size x) := by
  have h := (IsGaussian.of_posDef hA).summable_wave_mul_exp 0 C
  simpa only [wave_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos _ _)] using h

/-- The weight of a positive definite precision is summable. -/
theorem summable_wt (hA : A.PosDef) : Summable (wt A) := by
  simpa using summable_wt_exp hA 0

theorem mass_pos (hA : A.PosDef) : 0 < mass A :=
  (summable_wt hA).tsum_pos (fun x ↦ (wt_pos A x).le) 0 (wt_pos _ _)

/-- Linear functions are integrable under the integer Gaussian. -/
theorem summable_linear_wt (hA : A.PosDef) (v : ι → ℝ) :
    Summable fun x ↦ (embed x ⬝ᵥ v) * wt A x := by
  apply Complex.summable_ofReal.mp
  have h := summable_linear ((IsGaussian.of_posDef hA).summable_wave_mul_exp 0)
    0 (fun i ↦ (v i : ℂ))
  simpa [wave_zero, embed, intVec, dotProduct] using h

/-- Squares of linear functions are integrable under the integer Gaussian. -/
theorem summable_square_wt (hA : A.PosDef) (v : ι → ℝ) :
    Summable fun x ↦ (embed x ⬝ᵥ v) ^ 2 * wt A x := by
  let C := ∑ i, |v i|
  have h : ∀ x : ι → ℤ, |embed x ⬝ᵥ v| ≤ C * size x := by
    intro x
    have H := norm_dotProduct_le x (fun i ↦ (v i : ℂ))
    rw [show (intVec x ⬝ᵥ fun i ↦ (v i : ℂ)) = ↑(embed x ⬝ᵥ v) by
      simp [intVec, embed, dotProduct]] at H
    simpa [C, Real.norm_eq_abs, mul_comm] using H
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (sq_nonneg _) (wt_pos A x).le)
    (fun x ↦ ?_) (summable_wt_exp hA (2 * C))
  have hl := (h x).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [mul_comm, mul_assoc, two_mul, Real.exp_add, ← sq, ← sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hl _) (wt_pos A x).le

variable [DecidableEq ι]

theorem map_inv (hA : A.PosDef) :
    (A.map ((↑) : ℝ → ℂ))⁻¹ = A⁻¹.map ((↑) : ℝ → ℂ) := by
  apply inv_eq_left_inv
  ext i j
  have h := congrArg (fun M ↦ M i j) (nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'))
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.ofReal] using
    congrArg ((↑) : ℝ → ℂ) h

theorem dual_zero (hA : A.PosDef) (x : ι → ℤ) :
    dual (A.map ((↑) : ℝ → ℂ)) 0 x = ↑(wt A⁻¹ x) := by
  simp [dual, map_inv hA, dotProduct, mulVec, intVec, wt, embed]

/-- **Duality of the second moments.** For a positive definite matrix `A` and a vector `v`,
`moment A v = v·A⁻¹v / (2π) - moment A⁻¹ (A⁻¹ v)`. Compare arXiv:2012.01400v3, (5.11), with
`A = (-Δ)/(2πβ)` on the independent coordinates of the field. Here `A` may be any positive
definite matrix. -/
theorem dual_identity (hA : A.PosDef) (v : ι → ℝ) :
    moment A v = v ⬝ᵥ A⁻¹ *ᵥ v / (2 * π) - moment A⁻¹ (A⁻¹ *ᵥ v) := by
  let w := fun i ↦ (v i : ℂ)
  have hc := IsGaussian.of_posDef hA
  obtain ⟨c, -, h⟩ := hc.exists_tsum_eq
  have hz : (mass A : ℂ) = c * ↑(mass A⁻¹) := by
    simpa only [wave_zero, dual_zero hA, mass, Complex.ofReal_tsum] using h 0
  have hq : (∑' x, ↑((embed x ⬝ᵥ v) ^ 2 * wt A x) : ℂ) =
      c * (↑(v ⬝ᵥ A⁻¹ *ᵥ v / (2 * π)) * ↑(mass A⁻¹) -
        ∑' x, ↑((embed x ⬝ᵥ A⁻¹ *ᵥ v) ^ 2 * wt A⁻¹ x)) := by
    have H := hc.tsum_second_moment h 0 w w
    simp only [wave_zero, dual_zero hA, zero_add, map_inv hA] at H
    simpa [dotProduct, mulVec, intVec, w, embed, mass, sq, Complex.ofReal_tsum] using H
  have hp : (mass A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos hA).ne'
  have hn : (mass A⁻¹ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos hA.inv).ne'
  apply Complex.ofReal_injective
  rw [moment, moment, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_div, Complex.ofReal_tsum, hq, Complex.ofReal_div, Complex.ofReal_tsum]
  rw [div_eq_iff hp, hz]
  field_simp

end ManyBody.IntegerGaussian

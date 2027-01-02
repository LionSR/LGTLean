/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Translations

/-!
# A variance bound from a fourth-order finite difference

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite, and let `moment A v` be the mean
of `(x·v)²` under the integer Gaussian with weight `exp (-π x·Ax)` on `ℤ^ι`. We choose
translations in the bound `ManyBody.IntegerGaussian.moment_le_translations`. In each coordinate we
use the shifts `1, -1, 2, -2` with the coefficients `2/3, -2/3, -1/12, 1/12`; this is the finite
difference for the first derivative at zero that is exact on polynomials of degree at most four.
The outcome is

`(2π)² moment A v ≤ ∑_{i,j} v_i v_j R(2π A⁻¹_{ij})`, `R(x) = ∑_{r,s} c_r c_s exp (s_r s_s x) - x`,

with `s_r` the shifts and `c_r` the coefficients. In the power series of `R` all terms of degree
at most four vanish: the constant and the even ones because the coefficients are antisymmetric,
the linear one because the real Gaussian covariance has been subtracted, the cubic one by the
choice of the coefficients. No sign condition on the entries of `A` or of `A⁻¹` is imposed.

The starting identity is the matrix form of the covariance subtraction in arXiv:2012.01400v3,
(5.11).

## Main definitions

* `ManyBody.IntegerGaussian.remainder`: the function `R`.

## Main results

* `ManyBody.IntegerGaussian.moment_le_remainder`: the bound displayed above.
-/

open Matrix Finset
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

/-- The four shifts `1, -1, 2, -2` along one coordinate. -/
def step : Fin 4 → ℤ := ![1, -1, 2, -2]

/-- The coefficients `2/3, -2/3, -1/12, 1/12` of the shifts `1, -1, 2, -2` in the fourth-order
finite difference for the first derivative. -/
def coeff : Fin 4 → ℝ := ![2 / 3, -2 / 3, -1 / 12, 1 / 12]

theorem coeff_step : ∑ r, coeff r * step r = 1 := by
  norm_num [Fin.sum_univ_succ, coeff, step]

theorem abs_step_le (r : Fin 4) : |(step r : ℝ)| ≤ 2 := by
  fin_cases r <;> norm_num [step]

theorem abs_coeff_le (r : Fin 4) : |coeff r| ≤ 1 := by
  fin_cases r <;> norm_num [coeff]

/-- The function `R(x) = ∑_{r,s} c_r c_s exp (s_r s_s x) - x`, with `s = step` and `c = coeff`. -/
def remainder (x : ℝ) : ℝ :=
  (∑ r, ∑ s, coeff r * coeff s * Real.exp ((step r : ℝ) * step s * x)) - x

variable {ι : Type*} [DecidableEq ι]

/-- The integer vector with the single nonzero entry `step r` in the coordinate `i`, for the pair
`(i, r)`. -/
def shift (i : ι × Fin 4) : ι → ℤ := Pi.single i.1 (step i.2)

variable [Fintype ι] {A : Matrix ι ι ℝ}

theorem shift_dot (i : ι × Fin 4) (v : ι → ℝ) :
    embed (shift i) ⬝ᵥ v = (step i.2 : ℝ) * v i.1 := by
  simp [embed, shift, dotProduct, Pi.single_apply, ite_mul]

theorem shift_bilinear (A : Matrix ι ι ℝ) (i j : ι × Fin 4) :
    embed (shift i) ⬝ᵥ A *ᵥ embed (shift j) =
      (step i.2 : ℝ) * step j.2 * A i.1 j.1 := by
  rw [shift_dot]
  simp [embed, shift, mulVec, dotProduct, Pi.single_apply, mul_ite]
  ring

/-- The translations `shift (i, r)` with the coefficients `v_i coeff r` add up to the vector `v`. -/
theorem shift_spans (v w : ι → ℝ) :
    ∑ i : ι × Fin 4, v i.1 * coeff i.2 * (embed (shift i) ⬝ᵥ w) = v ⬝ᵥ w := by
  rw [Fintype.sum_prod_type, dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [shift_dot, ← mul_assoc, ← sum_mul]
  rw [show ∑ r, v i * coeff r * step r = v i by
    simp only [mul_assoc, ← mul_sum, coeff_step, mul_one]]

/-- For the translations `shift (i, r)` with coefficients `v_i coeff r`, the sum `cost` minus its
linear term equals `∑_{i,j} v_i v_j remainder (2π A_{ij})`. -/
theorem cost_shift (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    cost A shift (fun i ↦ v i.1 * coeff i.2) - 2 * π * (v ⬝ᵥ A *ᵥ v) =
      ∑ i, ∑ j, v i * v j * remainder (2 * π * A i j) := by
  simp only [cost, Fintype.sum_prod_type, shift_bilinear]
  simp only [dotProduct, mulVec, mul_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [remainder, mul_sub]
  congr 1
  · simp only [mul_sum]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    ring_nf
  · ring

/-- For positive definite `A` and every real vector `v`,
`(2π)² moment A v ≤ ∑_{i,j} v_i v_j remainder (2π A⁻¹_{ij})`. -/
theorem moment_le_remainder (hA : A.PosDef) (v : ι → ℝ) :
    (2 * π) ^ 2 * moment A v ≤ ∑ i, ∑ j, v i * v j * remainder (2 * π * A⁻¹ i j) := by
  rw [← cost_shift]
  exact moment_le_translations hA v shift _ (shift_spans v)

end ManyBody.IntegerGaussian

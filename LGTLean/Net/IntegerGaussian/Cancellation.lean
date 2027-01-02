/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Translations

/-!
# Fifth-order cancellation for the integer Gaussian

Use the centred first-difference formula exact on polynomials of degree
at most four, with shifts by one and by two sites in the charge lattice.
The constant and the even terms vanish by antisymmetry, the linear term
by duality and the cubic term by the choice of coefficients. The
resulting covariance bound is a quadratic-form bound. No sign
condition on the entries of the precision or covariance is imposed.
The starting identity is the matrix form of the covariance
subtraction in arXiv:2012.01400v3, (5.11).
-/

open Matrix Finset
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

/-- Four shifts on one coordinate of the dual lattice. -/
def step : Fin 4 → ℤ := ![1, -1, 2, -2]

/-- Fourth-order finite difference for the first derivative. -/
def coeff : Fin 4 → ℝ := ![2 / 3, -2 / 3, -1 / 12, 1 / 12]

theorem coeff_step : ∑ r, coeff r * step r = 1 := by
  norm_num [Fin.sum_univ_succ, coeff, step]

theorem abs_step_le (r : Fin 4) : |(step r : ℝ)| ≤ 2 := by
  fin_cases r <;> norm_num [step]

theorem abs_coeff_le (r : Fin 4) : |coeff r| ≤ 1 := by
  fin_cases r <;> norm_num [coeff]

/-- The covariance majorant before the power series bound. -/
def remainder (x : ℝ) : ℝ :=
  (∑ r, ∑ s, coeff r * coeff s * Real.exp ((step r : ℝ) * step s * x)) - x

variable {ι : Type*} [DecidableEq ι]

/-- Translate one integer coordinate. -/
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

theorem shift_spans (v w : ι → ℝ) :
    ∑ i : ι × Fin 4, v i.1 * coeff i.2 * (embed (shift i) ⬝ᵥ w) = v ⬝ᵥ w := by
  rw [Fintype.sum_prod_type, dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [shift_dot, ← mul_assoc, ← sum_mul]
  rw [show ∑ r, v i * coeff r * step r = v i by
    simp only [mul_assoc, ← mul_sum, coeff_step, mul_one]]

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

/-- Uniform in the dimension and valid for an arbitrary real probe. -/
theorem moment_le_remainder (hA : A.PosDef) (v : ι → ℝ) :
    (2 * π) ^ 2 * moment A v ≤ ∑ i, ∑ j, v i * v j * remainder (2 * π * A⁻¹ i j) := by
  rw [← cost_shift]
  exact moment_le_translations hA v shift _ (shift_spans v)

end ManyBody.IntegerGaussian

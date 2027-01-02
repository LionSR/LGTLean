/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Cancellation

/-!
# An integrable fifth-power bound on the covariance of integer heights

If the inverse precision has bounded row sums of fifth powers in absolute
value, all normalized linear probes of the integer Gaussian have bounded
variance. This allows inverse-distance decay in three dimensions. In
particular, uniform bounds do not require a fixed positive lower bound
on the least eigenvalue of the precision matrices.
-/

open Matrix Finset
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

private def poly (x : ℝ) : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24

private theorem abs_exp_sub_poly (x : ℝ) :
    |Real.exp x - poly x| ≤ |x| ^ 5 * Real.exp |x| := by
  have H := Complex.norm_exp_sub_sum_le_norm_mul_exp x 5
  rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs] at H
  have h : (∑ m ∈ range 5, (x : ℂ) ^ m / (m.factorial : ℂ)) = ↑(poly x) := by
    norm_num [Finset.sum_range_succ, Nat.factorial, poly]
  rw [h, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at H
  exact H

private theorem cancel (x : ℝ) :
    ∑ r, ∑ s, coeff r * coeff s * poly ((step r : ℝ) * step s * x) = x := by
  norm_num [Fin.sum_univ_succ, step, coeff, poly]
  ring

/-- All terms below fifth order cancel. -/
theorem abs_remainder (x : ℝ) :
    |remainder x| ≤ 16384 * |x| ^ 5 * Real.exp (4 * |x|) := by
  let t (r s : Fin 4) := (step r : ℝ) * step s * x
  have ht (r s : Fin 4) : |t r s| ≤ 4 * |x| := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num]
    simp only [t, abs_mul]
    gcongr <;> apply abs_step_le
  have h1 (r s : Fin 4) :
      |coeff r * coeff s * (Real.exp (t r s) - poly (t r s))| ≤
        (4 * |x|) ^ 5 * Real.exp (4 * |x|) := by
    rw [abs_mul, abs_mul]
    have hc : |coeff r| * |coeff s| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) (abs_coeff_le _)).trans (abs_coeff_le _)
    refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans
      ((abs_exp_sub_poly _).trans ?_)
    gcongr <;> exact ht _ _
  have h : remainder x =
      ∑ r, ∑ s, coeff r * coeff s * (Real.exp (t r s) - poly (t r s)) := by
    simp only [t, remainder, mul_sub, sum_sub_distrib, cancel]
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r : Fin 4, ∑ _s : Fin 4, (4 * |x|) ^ 5 * Real.exp (4 * |x|) :=
      sum_le_sum fun r _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ h1 r s)
    _ = _ := by simp; ring

variable {ι : Type*} [Fintype ι]

theorem quadratic_le_of_row (R : ι → ι → ℝ) (v : ι → ℝ) {M : ℝ}
    (hs : ∀ i j, R i j = R j i) (hrow : ∀ i, ∑ j, |R i j| ≤ M) :
    ∑ i, ∑ j, v i * v j * R i j ≤ M * ∑ i, v i ^ 2 := by
  let P (i j : ι) := v i ^ 2 * |R i j|
  have h : (∑ i, ∑ j, P i j) ≤ M * ∑ i, v i ^ 2 := by
    rw [mul_comm, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    simp only [P, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
  have he : (∑ i, ∑ j, P j i) ≤ M * ∑ i, v i ^ 2 := by
    rw [sum_comm]
    exact h
  have ha : 2 * (∑ i, ∑ j, v i * v j * R i j) ≤
      (∑ i, ∑ j, P i j) + ∑ i, ∑ j, P j i := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    simp only [P, hs j i]
    have hb : 2 * |v i| * |v j| ≤ v i ^ 2 + v j ^ 2 := by
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have hc := le_abs_self (v i * v j * R i j)
    rw [abs_mul, abs_mul] at hc
    nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (R i j))]
  linarith

variable [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- Susceptibility bound. A uniform bound on the fifth powers of the
rows of the inverse precision suffices for covariance in operator norm.
There is no lower cutoff on the elastic eigenvalues. -/
theorem moment_le_of_fifth (hA : A.PosDef) (v : ι → ℝ) {C S : ℝ}
    (hC : ∀ i j, |A⁻¹ i j| ≤ C) (hS : ∀ i, ∑ j, |A⁻¹ i j| ^ 5 ≤ S) :
    moment A v ≤ 16384 * (2 * π) ^ 3 * Real.exp (8 * π * C) * S * ∑ i, v i ^ 2 := by
  have hp := Real.pi_pos
  let M := 16384 * (2 * π) ^ 5 * Real.exp (8 * π * C)
  have hm : 0 ≤ M := by unfold M; positivity
  have hrow (i : ι) :
      ∑ j, |remainder (2 * π * A⁻¹ i j)| ≤ M * S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hS i) hm)
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ (abs_remainder _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), mul_pow]
    have h : 4 * (2 * π * |A⁻¹ i j|) ≤ 8 * π * C := by
      nlinarith [mul_le_mul_of_nonneg_left (hC i j) hp.le]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)).trans_eq ?_
    unfold M
    ring
  have hs : ∀ i j, remainder (2 * π * A⁻¹ i j) = remainder (2 * π * A⁻¹ j i) := by
    intro i j
    rw [hA.inv.isHermitian.isSymm.apply i j]
  have H := (moment_le_remainder hA v).trans (quadratic_le_of_row _ v hs hrow)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 * π) ^ 2)
  refine H.trans_eq ?_
  unfold M
  ring

end ManyBody.IntegerGaussian

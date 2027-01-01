/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import LGTLean.Reduction.BlochNearest

/-!
# The second moment of a torus character on a cube

Symmetry in each coordinate removes the factor of the dimension in
the pointwise estimate. The average of the squares of the integers
in the interval is exactly `r (r + 1) / 3`. The coefficient is sharp
to second order at zero momentum. This file belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT

private def intervalCos (r : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Icc (-(r : ℤ)) r, Real.cos (x * j)) / (2 * r + 1)

private theorem card_symmetric (r : ℕ) : (#(Icc (-(r : ℤ)) r) : ℝ) = 2 * r + 1 := by
  rw [Int.card_Icc, show ((r : ℤ) + 1 - -r).toNat = 2 * r + 1 by omega]
  push_cast
  rfl

private theorem abs_intervalCos_le (r : ℕ) (x : ℝ) : |intervalCos r x| ≤ 1 := by
  rw [intervalCos, abs_div, abs_of_pos (by positivity : 0 < 2 * (r : ℝ) + 1),
    div_le_iff₀ (by positivity), one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_one, card_symmetric]

private theorem sum_sq_symmetric (r : ℕ) :
    ∑ j ∈ Icc (-(r : ℤ)) r, (j : ℝ) ^ 2 = (2 * r + 1) * (r * (r + 1 : ℝ) / 3) := by
  let f (j : ℤ) := (j : ℝ) * (j - 1) * (1 - 2 * j) / 6
  have hf (j : ℤ) : (j : ℝ) ^ 2 = f j - f (j + 1) := by unfold f; push_cast; ring
  rw [← insert_right_Ico (show -(r : ℤ) ≤ r by omega), sum_insert (by simp),
    sum_congr rfl (fun j _ ↦ hf j), sum_Ico_int_sub]
  unfold f
  push_cast
  ring

private theorem one_sub_intervalCos_le (r : ℕ) (x : ℝ) :
    1 - intervalCos r x ≤ r * (r + 1 : ℝ) / 3 * (1 - Real.cos x) := by
  have h (j : ℤ) : 1 - Real.cos (x * j) ≤ (j : ℝ) ^ 2 * (1 - Real.cos x) := by
    simpa only [Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, one_mul, sq_abs] using
      one_sub_cos_sum_le (fun _ : Fin 1 ↦ x) (fun _ ↦ j) (r := |(j : ℝ)|) fun _ ↦ le_rfl
  have h1 := sum_le_sum (s := Icc (-(r : ℤ)) r) fun j _ ↦ h j
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, card_symmetric, ← sum_mul,
    sum_sq_symmetric] at h1
  rw [intervalCos, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith

private theorem sum_exp_symmetric (r : ℕ) (x : ℝ) :
    ∑ j ∈ Icc (-(r : ℤ)) r, Complex.exp (((x * j : ℝ) : ℂ) * Complex.I) =
      ((2 * r + 1) * intervalCos r x : ℝ) := by
  have hneg (j : ℤ) (h : j ∈ Icc (-(r : ℤ)) r) : -j ∈ Icc (-(r : ℤ)) r := by
    simp only [mem_Icc] at h ⊢
    omega
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, intervalCos]
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * r + 1 ≠ 0)]
  · simp only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
    apply eq_zero_of_neg_eq
    rw [← sum_neg_distrib]
    exact sum_nbij' Neg.neg Neg.neg hneg hneg (fun j _ ↦ neg_neg j) (fun j _ ↦ neg_neg j)
      fun j _ ↦ by rw [Int.cast_neg, mul_neg, Real.sin_neg]

variable {D : ℕ}

/-- The Fourier transform of the uniform measure on a cube is a
product of real normalized Dirichlet kernels. -/
theorem sum_cos_cube (r : ℕ) (k : Fin D → ℝ) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin D ↦ Icc (-(r : ℤ)) r),
      Real.cos (∑ μ, k μ * n μ) =
    (2 * r + 1 : ℝ) ^ D * ∏ μ, ((∑ j ∈ Icc (-(r : ℤ)) r,
      Real.cos (k μ * j)) / (2 * r + 1)) := by
  have h := prod_univ_sum (fun _ : Fin D ↦ Icc (-(r : ℤ)) r)
    (fun μ j ↦ Complex.exp (((k μ * j : ℝ) : ℂ) * Complex.I))
  simp_rw [sum_exp_symmetric, ← Complex.ofReal_prod, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum] at h
  simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, intervalCos]
    using congrArg Complex.re h.symm

private theorem one_sub_prod_le (u : Fin D → ℝ) (hu : ∀ i, |u i| ≤ 1) (s : Finset (Fin D)) :
    1 - ∏ i ∈ s, u i ≤ ∑ i ∈ s, (1 - u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h : ∏ j ∈ s, u j ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hu j
    rw [prod_insert hi, sum_insert hi]
    nlinarith [(abs_le.mp (hu i)).2]

/-- **Second-order estimate after averaging over a cube**.
No direction-count factor is lost to a triangle inequality. -/
theorem sum_one_sub_cos_cube_le (r : ℕ) (k : Fin D → ℝ) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin D ↦ Icc (-(r : ℤ)) r),
      (1 - Real.cos (∑ μ, k μ * n μ)) ≤
      (2 * r + 1 : ℝ) ^ D * (r * (r + 1 : ℝ) / 3) * ∑ μ, (1 - Real.cos (k μ)) := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset,
    prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, card_symmetric, sum_cos_cube,
    ← mul_one_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  exact (one_sub_prod_le (fun μ ↦ intervalCos r (k μ)) (fun _ ↦ abs_intervalCos_le _ _) univ).trans
    (sum_le_sum fun _ _ ↦ one_sub_intervalCos_le _ _)

end LGT

end

/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.CubicPair
import LGTLean.Net.CommutingPencil.Order

/-!
# Positive columns from a quadratic spectral equation

For a pair as in arXiv:2110.03521v1, equation (51b), the second matrix in
a basis diagonalising the first has an associated commuting pencil. Order
the eigenvalues of the first matrix in strictly decreasing order. Suppose
the second acts on each column as a quadratic polynomial in the eigenvalue, with
leading coefficient one half. Strict increase of the linear coefficients
then suffices for strict total positivity, provided that the columns and
the off-diagonal entries of the second matrix are positive.
-/

open Matrix

noncomputable section

namespace ManyBody.CommutingPencil

variable {ι κ : Type*} [Fintype ι] {Y : Matrix ι ι ℝ} {x : ι → ℝ} {a : ℝ}
    {Z : Matrix ι κ ℝ} {d : ℝ} {u v : κ → ℝ}

/-- The common positive denominator is written as `2d`. -/
def QuadraticModes (x : ι → ℝ) (Y : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ) (d : ℝ)
    (u v : κ → ℝ) : Prop :=
  ∀ i j, 2 * d * (Y * Z) i j = (d * x i ^ 2 + u j * x i + v j) * Z i j

theorem IsCubicPair.transpose [DecidableEq ι] (h : IsCubicPair (diagonal x) Y a) :
    IsCubicPair (diagonal x) Yᵀ a := by
  obtain ⟨p, v, f, he⟩ := h
  refine ⟨p, v, f, ?_⟩
  have ht := congrArg Matrix.transpose he
  simp only [transpose_sub, transpose_mul, diagonal_transpose, transpose_add, transpose_smul,
    transpose_one] at ht
  rw [← ht]
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem QuadraticModes.strictlyTotallyPos [LinearOrder ι] [LinearOrder κ]
    (hm : QuadraticModes x Y Z d u v)
    (h : IsCubicPair (diagonal x) Y a) (hx : StrictAnti x)
    (hy : ∀ i j, i ≠ j → 0 < Y i j) (hz : ∀ i j, 0 < Z i j)
    (hd : 0 < d) (hu : StrictMono u) : Z.IsStrictlyTotallyPos := by
  apply h.isQuadratic.strictlyTotallyPos
    (u := fun j ↦ 3 * u j / d) (v := fun j ↦ 3 * v j / d + a / 2) _ hx
  · intro j k hjk
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hu hjk) (by norm_num)) hd
  · intro j
    refine ⟨fun i ↦ hz i j, fun i ↦ ?_⟩
    change (pencil x Y a * Z) i j = _
    rw [pencil, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, diagonal_mul,
      Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination 6 * hm i j
  · intro i j hij
    rw [pencil_offDiag hij]
    exact mul_pos (by norm_num) (hy i j hij)

end ManyBody.CommutingPencil

/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.DoubleBracket
import LGTLean.Net.CommutingPencil.Triangles
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# From a double commutator to a commuting pencil

Take a basis diagonalising the first matrix in the quadratic relation of
arXiv:2110.03521v1, equation (51b), in the conventions of `IsCubicPair`.
A shift of the diagonal of the second matrix then produces a commuting
pencil with the cubic polynomial `-2x³`. We need no simplicity or sign
condition for this step.
-/

open Matrix

noncomputable section

namespace ManyBody.CommutingPencil

section Coordinates

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι]

/-- Express a matrix in two given bases, written as columns. -/
def coordinates (V : Matrix ι ι ℝ) (W : Matrix κ κ ℝ) :
    Matrix ι κ ℝ →ₗ[ℝ] Matrix ι κ ℝ where
  toFun M := V⁻¹ * (M * W)
  map_add' M N := by rw [Matrix.add_mul, Matrix.mul_add]
  map_smul' c M := by simp [Matrix.smul_mul, Matrix.mul_smul]

theorem coordinates_apply (V : Matrix ι ι ℝ) (W : Matrix κ κ ℝ) (M : Matrix ι κ ℝ) :
    coordinates V W M = V⁻¹ * (M * W) := rfl

theorem coordinates_mul [DecidableEq κ] (V : Matrix ι ι ℝ) {W : Matrix κ κ ℝ} (hW : IsUnit W)
    (U : Matrix τ τ ℝ) (M : Matrix ι κ ℝ) (N : Matrix κ τ ℝ) :
    coordinates V U (M * N) = coordinates V W M * coordinates W U N := by
  simp only [coordinates_apply, Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hW)]

theorem coordinates_eigen {V H : Matrix ι ι ℝ} {x : ι → ℝ} (hV : IsUnit V)
    (he : H * V = V * diagonal x) : coordinates V V H = diagonal x := by
  rw [coordinates_apply, he, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hV)]

theorem coordinates_one {V : Matrix ι ι ℝ} (hV : IsUnit V) : coordinates V V 1 = 1 := by
  rw [coordinates_apply, one_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hV)]

end Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V H Y : Matrix ι ι ℝ} {x : ι → ℝ} {a : ℝ}

theorem IsCubicPair.change (h : IsCubicPair H Y a) (hV : IsUnit V)
    (he : H * V = V * diagonal x) :
    IsCubicPair (diagonal x) (coordinates V V Y) a := by
  obtain ⟨p, v, f, hh⟩ := h
  refine ⟨p, v, f, ?_⟩
  have hm := congrArg (coordinates V V) hh
  simpa only [coordinates_mul V hV V, map_add, map_sub, map_smul, coordinates_eigen hV he,
    coordinates_one hV] using hm

theorem IsCubicPair.offDiag (h : IsCubicPair (diagonal x) Y a) {i j : ι} (hij : i ≠ j) :
    ((x i - x j) ^ 2 - a) * Y i j = 6 * (Y * Y) i j := by
  obtain ⟨p, v, f, hh⟩ := h
  have he := Matrix.ext_iff.mpr hh i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul,
    mul_diagonal, diagonal_apply_ne _ hij, Matrix.one_apply_ne hij] at he
  linear_combination he

/-- Shift the diagonal so that the commutator is given by a divided difference. -/
def pencil (x : ι → ℝ) (Y : Matrix ι ι ℝ) (a : ℝ) : Matrix ι ι ℝ :=
  (6 : ℝ) • Y + diagonal (fun i ↦ a / 2 - 3 * x i ^ 2)

omit [Fintype ι] in
theorem pencil_offDiag {i j : ι} (h : i ≠ j) : pencil x Y a i j = 6 * Y i j := by
  simp [pencil, h]

theorem IsCubicPair.isQuadratic (h : IsCubicPair (diagonal x) Y a) :
    IsQuadratic (pencil x Y a) x (fun i ↦ -2 * x i ^ 3) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  rw [pencil_offDiag hij, pencil, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    diagonal_mul, mul_diagonal, diagonal_apply_ne _ hij]
  linear_combination -6 * (x i - x j) * h.offDiag hij

end ManyBody.CommutingPencil

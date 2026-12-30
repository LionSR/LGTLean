/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Recurrence
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant formula for the block Krylov reduction

The determinant is the whole characteristic polynomial, including algebraic
multiplicities. The Schur complement calculation is an identity over the
polynomial ring, valid also at zero.
-/

open scoped InnerProductSpace
noncomputable section

namespace ManyBody.Krylov

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι] {W : Submodule ℂ H} {T : H →ₗ[ℂ] H} {b : ι → H} {x : κ → H}
  {a : ι → κ} {j : ι → ℕ} {m : κ → ℕ} {c : κ → ι → ℂ}

open Matrix Polynomial Finset

namespace IsShiftBasis

variable [DecidableEq ι] (h : IsShiftBasis W T b x a j m c)

theorem shift_eq_zero {i k : ι} (hik : j k ≤ j i) : h.shift i k = 0 := by
  simp only [shift, Matrix.of_apply]
  split
  next hi =>
    have hn := (h.next_spec i hi).2
    have hne : h.next i hi ≠ k := fun hk ↦ by rw [hk] at hn; omega
    exact ite_eq_right hne
  · rfl

theorem det_shift : h.shift.charmatrix.det = X ^ Fintype.card ι := by
  let Z := Matrix.diagonal (fun _ : ι ↦ (X : ℂ[X]))
  have hZ : Z.BlockTriangular j := Matrix.blockTriangular_diagonal _
  have he {i k : ι} (hik : j k ≤ j i) : h.shift.charmatrix i k = Z i k := by
    rw [Matrix.charmatrix_apply, h.shift_eq_zero hik, map_zero, sub_zero]
  have hB : h.shift.charmatrix.BlockTriangular j := fun _ _ hik ↦ (he hik.le).trans (hZ hik)
  have hdet : Z.det = X ^ Fintype.card ι := by simp [Z]
  rw [← hdet, hB.det, hZ.det]
  refine prod_congr rfl fun r _ ↦ congrArg Matrix.det ?_
  apply Matrix.ext
  rintro ⟨i, rfl⟩ ⟨k, hk⟩
  exact he hk.le

variable [DecidableEq κ] [Fintype κ]

theorem shift_mul_powers :
    h.shift.charmatrix * powers ℂ a j =
      (ends a j m).map C * Matrix.diagonal (fun r ↦ X ^ m r) := by
  ext i r : 1
  rw [Matrix.charmatrix, Matrix.sub_mul, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : j i + 1 < m (a i)
  · obtain ⟨ha, hj⟩ := h.next_spec i hi
    simp [Matrix.mul_apply, shift, ends, hi, ite_mul, apply_ite C]
    simp [powers, ha, hj, pow_succ', mul_ite]
  · have hj : m (a i) = j i + 1 := le_antisymm (le_of_not_gt hi) (h.bound i)
    by_cases he : a i = r
    · subst r
      simp [Matrix.mul_apply, shift, ends, powers, hj, pow_succ']
    · simp [Matrix.mul_apply, shift, ends, powers, hi, he]

theorem charmatrix_recurrence : h.recurrence.charmatrix =
    h.shift.charmatrix - (ends a j m).map C *
      (Matrix.of fun r i ↦ star (c r i)).map C := by
  rw [recurrence, Matrix.charmatrix, Matrix.charmatrix, ← sub_add_eq_sub_sub]
  congr 1
  ext i k : 1
  simp [Matrix.mul_apply]

omit [DecidableEq ι] in
/-- Exact characteristic polynomial, with multiplicities, of the restriction. -/
theorem det_reduced [FiniteDimensional ℂ W] :
    (reduced a j m c).det = (T.restrict h.invariant).charpoly := by
  classical
  have hZ : (Matrix.diagonal (fun r ↦ (X : ℂ[X]) ^ m r)).det = X ^ Fintype.card ι := by
    rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, h.sum_length]
  rw [reduced_eq_transfer, ← h.recurrence_charpoly, Matrix.charpoly, h.charmatrix_recurrence]
  exact (det_elimination _ _ _ _ _ h.shift_mul_powers (h.det_shift.trans hZ.symm)
    (by rw [hZ]; exact pow_ne_zero _ X_ne_zero)).symm

end IsShiftBasis

end ManyBody.Krylov

end

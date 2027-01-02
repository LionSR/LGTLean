/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring

/-!
# Determinants and characteristic polynomials for a rank-one update

Let `L` be a square matrix over a commutative ring and `x`, `y` vectors. Then

`det (L + x yᵀ) = det L + ∑ i, x i · det (L with the row i replaced by y)`.

For a diagonal matrix with the entries `d i` this is `∏ i, d i + ∑ i, x i y i ∏_{j ≠ i} d j`, and
the characteristic polynomial of `diag d + x yᵀ` is
`∏ i, (X - d i) - ∑ i, x i y i ∏_{j ≠ i} (X - d j)`. These are polynomial identities: no matrix has
to be invertible and the `d i` need not be distinct.

## Main definitions

* `ManyBody.secular d w`: the polynomial `∏ i, (X - d i) - ∑ i, w i ∏_{j ≠ i} (X - d j)`.

## Main results

* `ManyBody.det_add_vecMulVec`, `ManyBody.det_diagonal_add_vecMulVec`: the determinants.
* `ManyBody.charpoly_diagonal_add_vecMulVec`: the characteristic polynomial.
-/

open Finset Matrix Polynomial

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The determinant of a perturbation of rank one**: `det (L + x yᵀ)` is `det L` plus the sum over
`i` of `x i` times the determinant of `L` with the row `i` replaced by `y`. The matrix `L` need not
be invertible. -/
theorem det_add_vecMulVec {R : Type*} [CommRing R] (L : Matrix I I R) (x y : I → R) :
    (L + vecMulVec x y).det = L.det + ∑ i, x i * (L.updateRow i y).det := by
  -- add the perturbation row by row
  have h (s : Finset I) : (Matrix.of fun i j ↦ L i j + if i ∈ s then x i * y j else 0).det =
      L.det + ∑ i ∈ s, x i * (L.updateRow i y).det := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [notMem_empty, ite_false, add_zero, sum_empty]
      rfl
    | insert k s hk ih =>
      set A : Matrix I I R := Matrix.of fun i j ↦ L i j + if i ∈ s then x i * y j else 0 with hA
      have h1 : (Matrix.of fun i j ↦ L i j + if i ∈ insert k s then x i * y j else 0) =
          A.updateRow k (L k + x k • y) := by
        ext i j
        by_cases hi : i = k
        · subst hi
          simp
        · simp [hA, hi]
      have h2 : A.updateRow k (L k) = A := by
        ext i j
        by_cases hi : i = k
        · subst hi
          simp [hA, hk]
        · simp [updateRow_ne hi]
      have h3 : (A.updateRow k y).det = (L.updateRow k y).det := by
        refine det_eq_of_forall_row_eq_smul_add_const (fun i ↦ if i ∈ s then x i else 0) k
          (by simp [hk]) fun i j ↦ ?_
        by_cases hi : i = k
        · subst hi
          simp [hk]
        · by_cases his : i ∈ s <;> simp [updateRow_ne hi, hA, his]
      rw [h1, det_updateRow_add, det_updateRow_smul, h2, h3, ih, sum_insert hk]
      ring
  have h1 := h univ
  simp only [mem_univ, ite_true] at h1
  exact h1

variable {R : Type*} [CommRing R]

/-- `det (diag d + x yᵀ) = ∏ i, d i + ∑ i, x i y i ∏_{j ≠ i} d j`. The entries `d i` may vanish. -/
theorem det_diagonal_add_vecMulVec (d x y : I → R) :
    (diagonal d + vecMulVec x y).det = (∏ i, d i) +
      ∑ i, x i * y i * ∏ j ∈ univ.erase i, d j := by
  rw [det_add_vecMulVec, det_diagonal]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← cramer_transpose_apply, diagonal_transpose, cramer_eq_adjugate_mulVec,
    adjugate_diagonal, mulVec_diagonal]
  ring

/-- The polynomial `∏ i, (X - d i) - ∑ i, w i ∏_{j ≠ i} (X - d j)`. It is the characteristic
polynomial of `diag d + x yᵀ` if `w i = x i y i`. -/
def secular (d w : I → R) : R[X] :=
  (∏ i, (X - C (d i))) - ∑ i, C (w i) * ∏ j ∈ univ.erase i, (X - C (d j))

/-- The characteristic polynomial of `diag d + x yᵀ` is `secular d w` with `w i = x i y i`. -/
theorem charpoly_diagonal_add_vecMulVec (d x y : I → R) :
    (diagonal d + vecMulVec x y).charpoly = secular d (fun i ↦ x i * y i) := by
  have h : (diagonal d + vecMulVec x y).charmatrix =
      diagonal (fun i ↦ X - C (d i)) + vecMulVec (fun i ↦ -C (x i)) (fun j ↦ C (y j)) := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp [charmatrix, vecMulVec]
      ring
    · simp [charmatrix, h, vecMulVec]
  rw [Matrix.charpoly, h, det_diagonal_add_vecMulVec, secular]
  simp only [map_mul, neg_mul, sum_neg_distrib, sub_eq_add_neg]

end ManyBody

end

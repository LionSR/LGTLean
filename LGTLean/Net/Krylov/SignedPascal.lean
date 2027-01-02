/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.Jacobi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The signed Pascal matrix and tridiagonal matrices

Let `pascal n` be the matrix with entries `(-1) ^ j * j.choose i`, `0 ≤ i, j ≤ n`. Its column `j`
has the generating function `(-1) ^ j (1 + x) ^ j`, and it is invertible. Let `tri n l d r` be the
tridiagonal matrix with subdiagonal `l`, diagonal `d` and superdiagonal `r`. The file computes the
entries of `tri n l d r * pascal n` in terms of `j.choose (i - 1)`, `j.choose i` and
`j.choose (i + 1)`, and those of `pascal n * tri n b d r` in terms of the first two if
`r k = (k + 1) * a (k + 1)` for a sequence `a` and `b n = 0`. The rows and columns at the ends are
included. Comparing the two expressions is a way to show that `pascal n` conjugates one tridiagonal
matrix to another.

The application is to the missing-label problem of arXiv:2407.19181v2, lines 687–691.

## Main results

* `ManyBody.ThreeTerm.pascal_isUnit`: invertibility.
* `ManyBody.ThreeTerm.tri_mul_pascal`, `ManyBody.ThreeTerm.pascal_mul_tri`: the two products.
-/

open Matrix

noncomputable section

namespace ManyBody.ThreeTerm

/-- The binomial coefficient with lower index `i - 1`, zero at `i = 0`. -/
def previous (j i : ℕ) : ℝ := if 0 < i then j.choose (i - 1) else 0

/-- Pascal's rule `(j + 1).choose i = j.choose (i - 1) + j.choose i`. -/
theorem choose_step (j i : ℕ) :
    ((j + 1).choose i : ℝ) = previous j i + (j.choose i : ℝ) := by
  cases i <;> simp [previous, Nat.choose_succ_succ]

/-- `(j - i) * j.choose i = (i + 1) * j.choose (i + 1)`. -/
theorem choose_raise (j i : ℕ) :
    ((j : ℝ) - i) * j.choose i = ((i : ℝ) + 1) * j.choose (i + 1) := by
  rcases le_or_gt i j with h | h
  · rw [mul_comm _ (j.choose i : ℝ), mul_comm _ (j.choose (i + 1) : ℝ), ← Nat.cast_sub h,
      ← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : j < i + 1)]

/-- `(j - i + 1) * j.choose (i - 1) = i * j.choose i`. -/
theorem previous_raise (j i : ℕ) :
    ((j : ℝ) - i + 1) * previous j i = i * (j.choose i : ℝ) := by
  cases i with
  | zero => simp [previous]
  | succ i =>
    simp only [previous, Nat.succ_pos, ite_true, Nat.succ_sub_one, Nat.cast_succ]
    rw [show (j : ℝ) - (i + 1) + 1 = j - i by ring]
    exact choose_raise j i

/-- `j * (j - 1).choose i = (j - i) * j.choose i`. -/
theorem previous_column (j i : ℕ) :
    (j : ℝ) * ((j - 1).choose i : ℝ) = ((j : ℝ) - i) * j.choose i := by
  cases j with
  | zero => cases i <;> simp
  | succ j =>
    have e : ((j : ℝ) + 1) * j.choose i =
        ((j + 1).choose (i + 1) : ℝ) * (i + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq j i
    rw [choose_raise, Nat.succ_sub_one, Nat.cast_succ, e, mul_comm]

/-- The matrix with entries `(-1) ^ j * j.choose i`. Column `j` has generating function
`(-1)^j (1 + x)^j`. -/
def pascal (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  .of fun i j ↦ (-1 : ℝ) ^ j.val * j.val.choose i.val

/-- The signed Pascal matrix is invertible. -/
theorem pascal_isUnit (n : ℕ) : IsUnit (pascal n) := by
  have h : (pascal n).IsUpperTriangular := by
    intro i j hij
    simp [pascal, Nat.choose_eq_zero_of_lt (show j.val < i.val from hij)]
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, h.det_ne_zero_iff]
  intro i
  simp [Matrix.diag, pascal]

theorem pascal_zero {n : ℕ} (j : Fin (n + 1)) :
    pascal n 0 j = (-1 : ℝ) ^ j.val := by simp [pascal]

/-- The entries of the product of a tridiagonal matrix with the signed Pascal matrix. -/
theorem tri_mul_pascal {n : ℕ} (l d r : ℕ → ℝ) (i j : Fin (n + 1)) :
    (tri n l d r * pascal n) i j = (-1 : ℝ) ^ j.val *
      (l (i.val - 1) * previous j i + d i * j.val.choose i.val +
        r i * j.val.choose (i.val + 1)) := by
  change (tri n l d r *ᵥ (pascal n).col j) i = _
  rw [tri_mulVec]
  have hz : ¬i.val < n → (j.val.choose (i.val + 1) : ℝ) = 0 :=
    fun h ↦ by simp [Nat.choose_eq_zero_of_lt (show j.val < i.val + 1 by omega)]
  simp only [col_apply, pascal, of_apply, previous]
  split_ifs with h h' h'
  · ring
  · rw [hz h']
    ring
  · ring
  · rw [hz h']
    ring

/-- The entries of the product of the signed Pascal matrix with the tridiagonal matrix that has
subdiagonal `b`, diagonal `d` and superdiagonal `k ↦ (k + 1) * a (k + 1)`, when `b n = 0`. -/
theorem pascal_mul_tri {n : ℕ} (a b d : ℕ → ℝ) (hb : b n = 0) (i j : Fin (n + 1)) :
    (pascal n * tri n b d (fun k ↦ ((k : ℝ) + 1) * a (k + 1))) i j =
      (-1 : ℝ) ^ j.val * (-b j * previous j i +
        (d j - b j - a j * (j.val - (i.val : ℝ))) * j.val.choose i.val) := by
  change ((pascal n * _)ᵀ j i) = _
  rw [transpose_mul, tri_transpose]
  change (tri n _ _ _ *ᵥ (pascal n)ᵀ.col i) j = _
  rw [tri_mulVec]
  have e : (if h : 0 < j.val then
      (((j.val - 1 : ℕ) : ℝ) + 1) * a (j.val - 1 + 1) * (pascal n)ᵀ.col i ⟨j.val - 1, by omega⟩
      else 0) =
      -((-1 : ℝ) ^ j.val) * a j * (j.val - (i.val : ℝ)) * j.val.choose i.val := by
    split
    · rename_i h
      rw [← Nat.cast_add_one, Nat.sub_add_cancel h, col_apply, transpose_apply, pascal,
        of_apply]
      have hs : (-1 : ℝ) ^ j.val = (-1) ^ (j.val - 1) * -1 := by
        rw [← pow_succ, Nat.sub_add_cancel h]
      rw [hs]
      linear_combination a j * (-1 : ℝ) ^ (j.val - 1) * previous_column j i
    · rename_i h
      have hj : j.val = 0 := by omega
      rw [hj]
      cases hi : i.val <;> simp
  rw [e]
  simp only [col_apply, transpose_apply, pascal, of_apply]
  split
  · rw [pow_succ, choose_step]
    ring
  · rename_i h
    rw [show b j = 0 by rw [show j.val = n by omega, hb]]
    ring

end ManyBody.ThreeTerm

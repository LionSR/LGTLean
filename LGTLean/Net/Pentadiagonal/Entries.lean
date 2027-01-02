/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Product

/-!
# The bounds on the rows in terms of the coefficients

Let `operator n X` be the real five-diagonal matrix of order `n + 1` with coefficients `X`. In row
`i` its entries at the displacements `-2, -1, 1, 2` are `-d, -(c - d), -(a - b), -b`, and the
diagonal entry is `a + c + s`. Under the sign conditions `IsRegular n X` the sum of the absolute
values of the entries, weighted by `w ≥ 0`, is at most

  `(a + c + s) w i + (a - b) w (i+1) + b w (i+2) + (c - d) w (i-1) + d w (i-2)`,

with `w = 0` outside `0, …, n` (`absoluteRow`). This turns the hypothesis `RowBound`, on the matrix
entries of the operator, into an inequality for the five coefficients of each row. For the constant
weight one it suffices that `2 a + 2 c + s` is bounded.

## Main results

* `ManyBody.Pentadiagonal.RowBound.of_rows`, `ManyBody.Pentadiagonal.RowBound.of_diag`.
-/

open Matrix

noncomputable section

namespace ManyBody.Pentadiagonal

variable {n : ℕ} {X : Rows} {w : Seq n} {B : ℝ}

/-- The value of row `i` of the matrix on a sequence, in terms of the five entries. -/
theorem rowMap_one (x : Seq n) (i : ℤ) :
    rowMap n X 1 i x = (X i).diag * entry n i x -
      (((X i).a - (X i).b) * entry n (i + 1) x + (X i).b * entry n (i + 2) x +
      ((X i).c - (X i).d) * entry n (i - 1) x + (X i).d * entry n (i - 2) x) := by
  simp only [rowMap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Row.diag, add_sub_cancel_right, show i - 1 - 1 = i - 2 by omega,
    show i + 2 - 1 = i + 1 by omega]
  ring

/-- The diagonal entry times `w i` plus the absolute values of the off-diagonal entries of row `i`
times the values of `w`, with `w` extended by zero. -/
def absoluteRow (X : Rows) (w : Seq n) (i : ℤ) : ℝ :=
  (X i).diag * entry n i w +
  (((X i).a - (X i).b) * entry n (i + 1) w + (X i).b * entry n (i + 2) w +
  ((X i).c - (X i).d) * entry n (i - 1) w + (X i).d * entry n (i - 2) w)

/-- The absolute value `a - b` of the entry at displacement `1` is nonnegative. -/
theorem IsRegular.a_sub_b (hX : IsRegular n X) {i : ℤ} (hi : 0 ≤ i) (hin : i ≤ n) :
    0 ≤ (X i).a - (X i).b := by
  rcases hin.eq_or_lt with rfl | hin'
  · simp [hX.last]
  exact sub_nonneg.mpr (hX.forward _ hi hin').le

/-- The absolute value `c - d` of the entry at displacement `-1` is nonnegative. -/
theorem IsRegular.c_sub_d (hX : IsRegular n X) {i : ℤ} (hi : 0 ≤ i) (hin : i ≤ n) :
    0 ≤ (X i).c - (X i).d := by
  linarith only [hX.d i hi hin, hX.backward i hi hin]

private theorem row_lower (hX : IsRegular n X) (x : Seq n) (hx : ∀ j, |x j| = w j)
    (i : ℤ) (hi : 0 ≤ i) (hin : i ≤ n) : rowMap n X 1 i x ≤ absoluteRow X w i := by
  have he (j : ℤ) : |entry n j x| = entry n j w := by
    unfold entry
    split
    · exact hx _
    · simp
  have hl (j : ℤ) : -entry n j w ≤ entry n j x := (abs_le.mp (he j).le).1
  rw [rowMap_one]
  unfold absoluteRow
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (he i).le).2 (hX.diag hi hin).le,
    mul_le_mul_of_nonneg_left (hl (i + 1)) (hX.a_sub_b hi hin),
    mul_le_mul_of_nonneg_left (hl (i + 2)) (hX.b i (by omega) hin),
    mul_le_mul_of_nonneg_left (hl (i - 1)) (hX.c_sub_d hi hin),
    mul_le_mul_of_nonneg_left (hl (i - 2)) (hX.d i hi hin)]

/-- The matrix satisfies the row bound with constant `B` and weight `w ≥ 0` if
`absoluteRow X w i ≤ B w i` in every row. -/
theorem RowBound.of_rows (hX : IsRegular n X) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ n → absoluteRow X w i ≤ B * entry n i w) :
    RowBound (operator n X) w B := by
  intro i
  let a := LinearMap.toMatrix' (operator n X)
  let x : Seq n := fun j ↦ if 0 ≤ a i j then w j else -w j
  have hx (j) : |x j| = w j := by simp [x, apply_ite abs, abs_of_nonneg (hw j)]
  have he : ∑ j, |a i j| * w j = a.mulVecLin x i := by
    rw [mulVecLin_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold x
    split
    · next hj => rw [abs_of_nonneg hj]
    · next hj => rw [abs_of_neg (not_le.mp hj), neg_mul, mul_neg]
  rw [show a.mulVecLin = operator n X from LinearMap.mulVecLin_toMatrix' _] at he
  have hi := h i (by omega) (by omega)
  rw [entry_fin] at hi
  exact he.le.trans ((row_lower hX x hx i (by omega) (by omega)).trans hi)

/-- The matrix satisfies the row bound with constant `B` and weight one if the diagonal entry plus
`a + c` is at most `B` in every row. -/
theorem RowBound.of_diag (hX : IsRegular n X)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ n → (X i).diag + (X i).a + (X i).c ≤ B) :
    RowBound (operator n X) (fun _ ↦ 1) B := by
  apply RowBound.of_rows hX (fun _ ↦ zero_le_one)
  intro i hi hin
  have he (j : ℤ) : entry n j (fun _ ↦ 1) ≤ 1 := by
    unfold entry
    split
    · exact le_rfl
    · exact zero_le_one
  have hi' : entry n i (fun _ ↦ 1) = 1 := by simp [entry, hi, hin]
  unfold absoluteRow
  rw [hi']
  linarith only [h i hi hin, mul_le_mul_of_nonneg_left (he (i + 1)) (hX.a_sub_b hi hin),
    mul_le_mul_of_nonneg_left (he (i + 2)) (hX.b i (by omega) hin),
    mul_le_mul_of_nonneg_left (he (i - 1)) (hX.c_sub_d hi hin),
    mul_le_mul_of_nonneg_left (he (i - 2)) (hX.d i hi hin)]

end ManyBody.Pentadiagonal

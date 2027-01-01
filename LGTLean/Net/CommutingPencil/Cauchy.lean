/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cauchy minors with two homogeneous coordinates

The entries are the reciprocals of `r i * u j + s i * v j`. Allowing a zero
coordinate avoids taking limits at the ends of the ordered eigenvalue lists.
Eliminating the first column leaves a matrix of the same form multiplied by
one factor per row and one per column.

We use the rectangular form of strict total positivity in
`docs/conjectures/seventh_casimir.md` (motivation, arXiv:2407.19181v2,
lines 883–885). The determinant formula itself needs no order or sign hypotheses.
-/

open Matrix Finset

noncomputable section

namespace Matrix

variable {ι κ : Type*} {K : Type*} {n : ℕ}

section Field

variable [Field K]

/-- First pivot and its Schur complement, with the original order of the indices. -/
theorem det_first_pivot (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hp : A 0 0 ≠ 0) :
    A.det = A 0 0 *
      (Matrix.of fun i j : Fin n => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ).det := by
  let g : Fin (n + 1) → K := fun i => if i = 0 then 0 else -(A i 0 / A 0 0)
  let e : Fin (n + 1) → K := fun i => if i = 0 then 1 else 0
  let B := 1 + replicateCol Unit g * replicateRow Unit e
  have hb : B.det = 1 := by
    unfold B
    rw [det_one_add_replicateCol_mul_replicateRow]
    simp [e, dotProduct, Fin.sum_univ_succ, g]
  have hba (i j : Fin (n + 1)) : (B * A) i j = A i j + g i * A 0 j := by
    unfold B
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    simp [Matrix.mul_apply, e]
  have h₀ : (B * A) 0 0 = A 0 0 := by simp [hba, g]
  have hs (i : Fin n) : (B * A) i.succ 0 = 0 := by
    simp [hba, g, div_mul_cancel₀ _ hp]
  have hsub : (B * A).submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin n => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ := by
    ext i j
    simp [hba, g, sub_eq_add_neg]
  calc
    _ = (B * A).det := by rw [det_mul, hb, one_mul]
    _ = _ := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      simp only [hs, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero, pow_zero,
        one_mul, h₀, Fin.succAbove_zero, hsub]

/-- The product of the two by two minors of the two columns `r,s` in index order. -/
def bracketProd (r s : Fin n → K) : K :=
  ∏ i, ∏ j, if i < j then r i * s j - s i * r j else 1

private theorem bracketProd_succ (r s : Fin (n + 1) → K) :
    bracketProd r s = (∏ j : Fin n, (r 0 * s j.succ - s 0 * r j.succ)) *
      bracketProd (r ∘ Fin.succ) (s ∘ Fin.succ) := by
  unfold bracketProd
  rw [Fin.prod_univ_succ]
  simp [Fin.prod_univ_succ, Fin.succ_pos]

private theorem cauchy_step {r s u v r' s' u' v' : K}
    (hi : r' * u + s' * v ≠ 0) (hj : r * u' + s * v' ≠ 0)
    (hij : r' * u' + s' * v' ≠ 0) :
    (r' * u' + s' * v')⁻¹ - (r' * u + s' * v)⁻¹ / (r * u + s * v)⁻¹ * (r * u' + s * v')⁻¹ =
      ((r * s' - s * r') * (r' * u + s' * v)⁻¹) *
        (((v * u' - u * v') * (r * u' + s * v')⁻¹) * (r' * u' + s' * v')⁻¹) := by
  rw [div_inv_eq_mul]
  have hj' : u' * r + v' * s ≠ 0 := by rwa [mul_comm u', mul_comm v']
  field_simp [hi, hj, hij, hj']
  ring

/-- Homogeneous Cauchy determinant, including zero homogeneous coordinates.
All signs are fixed by the order of the pairs in `bracketProd`. -/
theorem det_homogeneousCauchy (r s u v : Fin n → K)
    (h : ∀ i j, r i * u j + s i * v j ≠ 0) :
    (Matrix.of fun i j => (r i * u j + s i * v j)⁻¹).det =
      bracketProd r s * bracketProd v u * ∏ i, ∏ j, (r i * u j + s i * v j)⁻¹ := by
  induction n with
  | zero => simp [bracketProd]
  | succ n ih =>
    let R (i : Fin n) := (r 0 * s i.succ - s 0 * r i.succ) * (r i.succ * u 0 + s i.succ * v 0)⁻¹
    let C (j : Fin n) := (v 0 * u j.succ - u 0 * v j.succ) * (r 0 * u j.succ + s 0 * v j.succ)⁻¹
    let B : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j => (r i.succ * u j.succ + s i.succ * v j.succ)⁻¹
    have e : (Matrix.of fun i j : Fin n =>
        (r i.succ * u j.succ + s i.succ * v j.succ)⁻¹ -
        (r i.succ * u 0 + s i.succ * v 0)⁻¹ / (r 0 * u 0 + s 0 * v 0)⁻¹ *
        (r 0 * u j.succ + s 0 * v j.succ)⁻¹) =
        Matrix.of fun i j => R i * (Matrix.of fun k l => C l * B k l) i j := by
      ext i j
      exact cauchy_step (h i.succ 0) (h 0 j.succ) (h i.succ j.succ)
    have hb := ih (r ∘ Fin.succ) (s ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ)
      (fun i j => h i.succ j.succ)
    rw [det_first_pivot _ (inv_ne_zero (h 0 0))]
    simp only [Matrix.of_apply]
    rw [e, det_mul_column, det_mul_row]
    change B.det = _ at hb
    rw [hb, bracketProd_succ, bracketProd_succ]
    simp only [R, C, Fin.prod_univ_succ, prod_mul_distrib, Function.comp_apply]
    ring

end Field

section OrderedRing

variable [PartialOrder ι] [PartialOrder κ] [CommRing K] [PartialOrder K]
    {A : Matrix ι κ K}

/-- Every square minor, with both lists in increasing order, is positive.
The two index types may differ. -/
def IsStrictlyTotallyPos (A : Matrix ι κ K) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄, StrictMono rows → StrictMono cols →
    0 < (A.submatrix rows cols).det

theorem IsStrictlyTotallyPos.pos (hA : A.IsStrictlyTotallyPos) (i : ι) (j : κ) :
    0 < A i j := by
  have hm : StrictMono (fun _ : Fin 1 => i) := fun _ _ _ => by omega
  have hn : StrictMono (fun _ : Fin 1 => j) := fun _ _ _ => by omega
  simpa only [det_unique, submatrix_apply] using hA hm hn

theorem IsStrictlyTotallyPos.isTotallyNonneg {B : Matrix ι ι K}
    (hB : B.IsStrictlyTotallyPos) : B.IsTotallyNonneg :=
  fun _ _ _ hr hc => (hB hr hc).le

theorem IsStrictlyTotallyPos.transpose (hA : A.IsStrictlyTotallyPos) :
    Aᵀ.IsStrictlyTotallyPos := by
  intro k r c hr hc
  rw [← transpose_submatrix, det_transpose]
  exact hA hc hr

variable [IsStrictOrderedRing K]

theorem IsStrictlyTotallyPos.scale_rows (hA : A.IsStrictlyTotallyPos)
    {d : ι → K} (hd : ∀ i, 0 < d i) :
    (Matrix.of fun i j => d i * A i j).IsStrictlyTotallyPos := by
  intro k r c hr hc
  change 0 < (Matrix.of fun i j => d (r i) * (A.submatrix r c) i j).det
  rw [det_mul_column]
  exact mul_pos (prod_pos fun i _ => hd (r i)) (hA hr hc)

theorem IsStrictlyTotallyPos.scale_cols (hA : A.IsStrictlyTotallyPos)
    {d : κ → K} (hd : ∀ i, 0 < d i) :
    (Matrix.of fun i j => d j * A i j).IsStrictlyTotallyPos :=
  (hA.transpose.scale_rows hd).transpose

end OrderedRing

section OrderedField

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem bracketProd_pos {r s : Fin n → K}
    (h : ∀ i j, i < j → 0 < r i * s j - s i * r j) : 0 < bracketProd r s := by
  refine prod_pos fun i _ => prod_pos fun j _ => ?_
  split_ifs with hij
  · exact h i j hij
  exact zero_lt_one

/-- Positive homogeneous Cauchy matrices with the two sets of directions in
opposite order have strictly positive minors of every possible size. -/
theorem isStrictlyTotallyPos_homogeneousCauchy [PartialOrder ι] [PartialOrder κ]
    {r s : ι → K} {u v : κ → K} (hd : ∀ i j, 0 < r i * u j + s i * v j)
    (hr : ∀ i j, i < j → 0 < r i * s j - s i * r j)
    (hu : ∀ i j, i < j → 0 < v i * u j - u i * v j) :
    (Matrix.of fun i j => (r i * u j + s i * v j)⁻¹).IsStrictlyTotallyPos := by
  intro k rows cols hi hj
  change 0 < (Matrix.of fun i j => (r (rows i) * u (cols j) + s (rows i) * v (cols j))⁻¹).det
  erw [det_homogeneousCauchy (r ∘ rows) (s ∘ rows) (u ∘ cols) (v ∘ cols)
    (fun i j => (hd (rows i) (cols j)).ne')]
  exact mul_pos (mul_pos (bracketProd_pos fun _ _ h => hr _ _ (hi h))
    (bracketProd_pos fun _ _ h => hu _ _ (hj h)))
    (prod_pos fun _ _ => prod_pos fun _ _ => inv_pos.mpr (hd _ _))

end OrderedField

end Matrix

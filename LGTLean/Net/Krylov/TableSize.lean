/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.EvenBand

/-!
# The number of products in the determinant recurrence for band matrices

Let `M` be an `n × n` matrix of bandwidth `w` with units on its outermost upper diagonal,
`n = m + w`. Its determinant is computed from an `m × w` table, filled by forward substitution, and
a `w × w` matrix of residuals (`table` and `shoot`). This file records which entries enter:

* an entry of the table depends on the entries of the same column in the `2w` preceding rows
  (`table_step`);
* an entry of the residual matrix depends on the last `2w` rows of the table
  (`IsBand.shoot_apply`).

Counting one product for each such dependence gives at most `2 w² (m + w)` products
(`dependencyCount_le`), which is linear in `n` for fixed `w`. This is an arithmetic count: it does
not include the product of the pivots, the final `w × w` determinant, or the sizes of the numbers,
and it says nothing about the evaluation of these definitions by Lean.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {m n w b : ℕ}

/-- The last `b` of the `m` row indices: those with `m ≤ l + b`. -/
def suffix (m b : ℕ) : Finset (Fin m) :=
  univ.filter fun l ↦ m ≤ l.val + b

/-- There are at most `b` indices in the last `b` rows. -/
theorem card_suffix_le (m b : ℕ) : (suffix m b).card ≤ b := by
  refine le_trans (card_le_card_of_injOn (fun l ↦ m - 1 - l.val)
    (t := range b) ?_ ?_) (card_range _).le
  · intro l hl
    simp only [suffix, mem_coe, mem_filter, mem_univ, true_and] at hl
    rw [mem_coe, mem_range]
    dsimp only
    omega
  · intro l _ k _ he
    dsimp only at he
    omega

/-- The recursion for the table: row `i` is obtained from the `2w` preceding rows. -/
theorem table_step (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Fin n → R)
    (i : Fin m) (j : Fin w) :
    table h M d i j = inversePivots h d i *
      (-(rotated h M).toBlocks₁₂ i j - ∑ l ∈ previous (2 * w) i,
        (rotated h M).toBlocks₁₁ i l * table h M d l j) :=
  forward_step _ _ _ _ _ _

/-- The residual matrix depends only on the last `2w` rows of the table. -/
theorem IsBand.shoot_apply {M : Matrix (Fin n) (Fin n) R} {d : Fin n → Fin n → R}
    (hM : IsBand w M d) (h : n = m + w) (i j : Fin w) :
    shoot h M d i j =
      (∑ l ∈ suffix m (2 * w), (rotated h M).toBlocks₂₁ i l * table h M d l j) +
        (rotated h M).toBlocks₂₂ i j := by
  rw [shoot, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  refine (Finset.sum_subset (subset_univ _) fun l _ hl ↦ ?_).symm
  simp only [suffix, mem_filter, mem_univ, true_and] at hl
  apply mul_eq_zero_of_left
  apply hM.left (rows h (.inr i)) (columns h (.inl l))
  rw [rows_inr, columns_inl]
  omega

/-- The number of products of a matrix entry with an earlier table entry, in the computation of the
`m × w` table and of the `w × w` residual matrix. The final determinant of order `w` and the
product of the pivots are not counted. -/
def dependencyCount (m w : ℕ) : ℕ :=
  (∑ i : Fin m, w * (previous (2 * w) i).card) + w * w * (suffix m (2 * w)).card

/-- At most `2 w² (m + w)` products are needed for the table and the residual matrix. -/
theorem dependencyCount_le (m w : ℕ) : dependencyCount m w ≤ 2 * w ^ 2 * (m + w) := by
  have he : ∑ i : Fin m, w * (previous (2 * w) i).card ≤ m * (w * (2 * w)) := by
    simpa using (sum_le_sum (s := univ) fun i _ ↦
      Nat.mul_le_mul_left w (card_previous_le (m := m) (2 * w) i))
  apply le_trans (Nat.add_le_add he (Nat.mul_le_mul_left (w * w) (card_suffix_le m (2 * w))))
  exact le_of_eq (by ring)

end ManyBody.Band

end

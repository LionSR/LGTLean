/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.EvenBand

/-!
# Size and dependencies of the recurrence

The table has `m * w` entries. Every entry depends only on the last `2w`
rows, and every residual depends only on the last `2w` rows of the finished
table. These are arithmetic dependency bounds. They do not count bit operations
or assert memoization by the Lean evaluator.

This accounting can move to QICLean together with the band solver once the
application interface has settled.
-/

open Matrix Finset
noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {m n w b : ℕ}

/-- Suffix of the table needed by the residual matrix. -/
def suffix (m b : ℕ) : Finset (Fin m) :=
  univ.filter fun l ↦ m ≤ l.val + b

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

theorem table_step (h : n = m + w) (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Fin n → R)
    (i : Fin m) (j : Fin w) :
    table h M d i j = inversePivots h d i *
      (-(rotated h M).toBlocks₁₂ i j - ∑ l ∈ previous (2 * w) i,
        (rotated h M).toBlocks₁₁ i l * table h M d l j) :=
  forward_step _ _ _ _ _ _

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

/-- Count predecessor products in the forward and residual tables. The final
order-`w` determinant and the pivot product are separate. -/
def dependencyCount (m w : ℕ) : ℕ :=
  (∑ i : Fin m, w * (previous (2 * w) i).card) + w * w * (suffix m (2 * w)).card

theorem dependencyCount_le (m w : ℕ) : dependencyCount m w ≤ 2 * w ^ 2 * (m + w) := by
  have he : ∑ i : Fin m, w * (previous (2 * w) i).card ≤ m * (w * (2 * w)) := by
    simpa using (sum_le_sum (s := univ) fun i _ ↦
      Nat.mul_le_mul_left w (card_previous_le (m := m) (2 * w) i))
  apply le_trans (Nat.add_le_add he (Nat.mul_le_mul_left (w * w) (card_suffix_le m (2 * w))))
  exact le_of_eq (by ring)

end ManyBody.Band

end

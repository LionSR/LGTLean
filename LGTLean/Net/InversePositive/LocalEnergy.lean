/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.FiveColumn
import LGTLean.Net.InversePositive.ShiftedBlock

/-!
# A criterion for the shifted block of a five-diagonal matrix

Let `A` be a five-diagonal real matrix of order `n + 1` whose entries at distance two above the
diagonal are all equal to `-r`. In the matrix `shifted A`, obtained by deleting the last row and the
first column, the diagonal entries are `A i (i+1)`, and the first off-diagonals are `-r` and
`A i i`. In the symmetric part the two combine to `A i i - r`, which can be small although each is
large. If

  `r + |A i i - r| + (l i + u i) / 4 < -A i (i+1)`,
  `r + |A (i+1) (i+1) - r| + (l i + u i) / 4 < -A i (i+1)`,

for `i < n`, where `l, u ≥ 0` and the entries `A j (i+1)` at distance one and two below the diagonal
have absolute value at most `u i / 4` and at most `l j / 4` (`EdgeBudget A r l u`), then
`M = shifted A` satisfies `2 (r + M i i) + ∑ j ≠ i, |M i j + M j i| < 0` for every `i`
(`NegativeEnergy M r`): its symmetric part is smaller than `-r`.

## Main definitions

* `ManyBody.InversePositive.EdgeBudget`.

## Main results

* `ManyBody.InversePositive.EdgeBudget.energy`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}

private def halfRow (a b : ℝ) (i j : Fin n) :=
  (if i.val + 1 = j.val then |a| else 0) + (if i.val + 2 = j.val then b else 0) +
    (if i.val + 3 = j.val then b else 0)

private theorem halfRow_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (i j : Fin n) :
    0 ≤ halfRow a b i j :=
  add_nonneg (add_nonneg (ite_nonneg (abs_nonneg _) le_rfl) (ite_nonneg hb le_rfl))
    (ite_nonneg hb le_rfl)

private theorem right_sum (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (i : Fin n) :
    ∑ j, halfRow a b i j ≤ |a| + b + b := by
  simp only [halfRow, sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
  all_goals apply sum_if_unique _ _ (by positivity); intros; omega

private theorem left_sum (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (i : Fin n) :
    ∑ j, halfRow a b j i ≤ |a| + b + b := by
  simp only [halfRow, sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
  all_goals apply sum_if_unique _ _ (by positivity); intros; omega

/-- Inequalities for the entries of a five-diagonal matrix with constant entries `-r` at distance
two above the diagonal that imply a bound on the symmetric part of `shifted A`. -/
structure EdgeBudget (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : ℝ)
    (l u : Fin n → ℝ) : Prop where
  /-- Entries at distance more than two from the diagonal vanish. -/
  far : ∀ i j : Fin (n + 1), i.val + 2 < j.val ∨ j.val + 2 < i.val → A i j = 0
  /-- The entries at distance two above the diagonal equal `-r`. -/
  outer : ∀ i j : Fin n, i.val + 1 = j.val → A i.castSucc j.succ = -r
  /-- The bounds `l` are nonnegative. -/
  left : ∀ i, 0 ≤ l i
  /-- The bounds `u` are nonnegative. -/
  right : ∀ i, 0 ≤ u i
  /-- The inequality with the diagonal entry in the row of `A i (i+1)`. -/
  before : ∀ i, r + |A i.castSucc i.castSucc - r| + (l i + u i) / 4 < -A i.castSucc i.succ
  /-- The inequality with the diagonal entry in the column of `A i (i+1)`. -/
  after : ∀ i, r + |A i.succ i.succ - r| + (l i + u i) / 4 < -A i.castSucc i.succ
  /-- The entry of `A` in row `j` and column `i + 1`, at distance one or two below the diagonal, has
  absolute value at most `u i / 4` and at most `l j / 4`. -/
  backward : ∀ i j : Fin n, i.val + 2 = j.val ∨ i.val + 3 = j.val →
    |A j.castSucc i.succ| ≤ u i / 4 ∧ |A j.castSucc i.succ| ≤ l j / 4

variable {l u : Fin n → ℝ}

private theorem EdgeBudget.half (h : EdgeBudget A r l u) (i j : Fin n)
    (hij : i < j) (a b : ℝ) (hb : 0 ≤ b)
    (ha : i.val + 1 = j.val → a = A i.succ i.succ - r)
    (hc : i.val + 2 = j.val ∨ i.val + 3 = j.val → |A j.castSucc i.succ| ≤ b) :
    combined (shifted A) i j ≤ halfRow a b i j := by
  rw [combined, ite_eq_right hij.ne, shifted, submatrix_apply, submatrix_apply]
  by_cases he : i.val + 1 = j.val
  · rw [h.outer i j he, show j.castSucc = i.succ from Fin.ext he.symm, ha he, add_comm,
      ← sub_eq_add_neg]
    simp [halfRow, he, show i.val + 2 ≠ j.val by omega, show i.val + 3 ≠ j.val by omega]
  rw [h.far i.castSucc j.succ (by simp; omega), zero_add]
  by_cases hf : i.val + 2 = j.val ∨ i.val + 3 = j.val
  · refine (hc hf).trans ?_
    unfold halfRow
    split_ifs <;> first | omega | linarith [abs_nonneg a]
  · rw [h.far j.castSucc i.succ (by simp; omega), abs_zero]
    exact halfRow_nonneg _ hb _ _

/-- Under the inequalities `EdgeBudget A r l u`, the matrix `shifted A` satisfies `NegativeEnergy`
with the constant `r`. -/
theorem EdgeBudget.energy (h : EdgeBudget A r l u) : NegativeEnergy (shifted A) r := by
  intro i
  let a := A i.castSucc i.castSucc - r
  let b := A i.succ i.succ - r
  have hl := div_nonneg (h.left i) (by norm_num : (0 : ℝ) ≤ 4)
  have hr := div_nonneg (h.right i) (by norm_num : (0 : ℝ) ≤ 4)
  have he : ∑ j, combined (shifted A) i j ≤ (|a| + l i / 4 + l i / 4) +
      (|b| + u i / 4 + u i / 4) := by
    apply le_trans _ (add_le_add (left_sum a hl i) (right_sum b hr i))
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact le_add_of_nonneg_of_le (halfRow_nonneg _ hl _ _)
        (h.half i j hij _ _ hr (fun _ ↦ rfl) fun he ↦ (h.backward _ _ he).1)
    · simp [combined, halfRow]
    · rw [combined_symm]
      exact le_add_of_le_of_nonneg
        (h.half j i hji _ _ hl (fun he ↦ by rw [show j.succ = i.castSucc from Fin.ext he])
          fun he ↦ (h.backward _ _ he).2) (halfRow_nonneg _ hr _ _)
  unfold a b at he
  change 2 * (r + A i.castSucc i.succ) + _ < _
  linarith only [he, h.before i, h.after i]

end ManyBody.InversePositive

end

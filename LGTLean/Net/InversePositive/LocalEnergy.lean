/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.FiveColumn
import LGTLean.Net.InversePositive.ShiftedBlock

/-!
# Local estimates for the shifted block

A constant outer diagonal cancels most of the main diagonal in the
symmetric part. Two more bands on each side have to be budgeted.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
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

/-- Pointwise sufficient conditions for the shifted energy test. -/
structure EdgeBudget (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : ℝ)
    (l u : Fin n → ℝ) : Prop where
  far : ∀ i j : Fin (n + 1), i.val + 2 < j.val ∨ j.val + 2 < i.val → A i j = 0
  outer : ∀ i j : Fin n, i.val + 1 = j.val → A i.castSucc j.succ = -r
  left : ∀ i, 0 ≤ l i
  right : ∀ i, 0 ≤ u i
  before : ∀ i, r + |A i.castSucc i.castSucc - r| + (l i + u i) / 4 < -A i.castSucc i.succ
  after : ∀ i, r + |A i.succ i.succ - r| + (l i + u i) / 4 < -A i.castSucc i.succ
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

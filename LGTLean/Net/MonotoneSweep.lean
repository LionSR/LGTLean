/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted counting under a monotone boundary

Count pairs satisfying a predicate that is antitone in the first index
and monotone in the second. A step discards one row or one column. No array
of weights is needed. Two forward streams and the remaining column weight
suffice. This counting lemma is independent of gauge theory and belongs in
QICLean.
-/

open Finset

namespace ManyBody.MonotoneSweep

/-- A stream that advances from index k to index k + 1. Only the first state
is needed at run time. -/
structure Row (σ : Type) where
  state : ℕ → σ
  advance : ℕ → σ → σ
  read : ℕ → σ → ℕ
  next : ∀ i, advance i (state i) = state (i + 1)

variable {σ τ : Type} (A : Row σ) (B : Row τ) {m n : ℕ}
  (P : ℕ → ℕ → Prop) [DecidableRel P]

/-- The reference sequence. -/
def Row.coeff (a : Row σ) (i : ℕ) := a.read i (a.state i)

/-- Truth extends to the right, falsity extends downwards. -/
structure Staircase (P : ℕ → ℕ → Prop) (m n : ℕ) : Prop where
  right : ∀ i < m, ∀ j k, j ≤ k → k < n → P i j → P i k
  down : ∀ j < n, ∀ i k, i ≤ k → k < m → ¬P i j → ¬P k j

/-- Tail recursion. Each comparison consumes one unit of fuel, and the two
streams need not be materialized. -/
def sweep (m n : ℕ) : ℕ → ℕ → ℕ → σ → τ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, acc => acc
  | fuel + 1, i, j, a, b, tail, acc =>
    if i < m ∧ j < n then
      if P i j then
        sweep m n fuel (i + 1) j (A.advance i a) b tail (acc + A.read i a * tail)
      else
        sweep m n fuel i (j + 1) a (B.advance j b) (tail - B.read j b) acc
    else acc

private theorem sweep_spec (h : Staircase P m n)
    (fuel i j acc : ℕ) (hf : (m - i) + (n - j) ≤ fuel) :
    sweep A B P m n fuel i j (A.state i) (B.state j) (∑ l ∈ Ico j n, B.coeff l) acc =
      acc + ∑ k ∈ Ico i m, ∑ l ∈ Ico j n, if P k l then A.coeff k * B.coeff l else 0 := by
  induction fuel generalizing i j acc with
  | zero =>
    have hi : m ≤ i := by omega
    simp [sweep, Ico_eq_empty_of_le hi]
  | succ fuel ih =>
    rw [sweep]
    split
    · rename_i hij
      obtain ⟨hi, hj⟩ := hij
      split
      · rename_i hp
        rw [A.next, ih _ _ _ (by omega), sum_eq_sum_Ico_succ_bot hi, ← add_assoc]
        have he : ∑ l ∈ Ico j n, (if P i l then A.coeff i * B.coeff l else 0) =
            A.read i (A.state i) * ∑ l ∈ Ico j n, B.coeff l := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun l hl ↦ ?_
          rw [ite_eq_left (h.right i hi j l (mem_Ico.1 hl).1 (mem_Ico.1 hl).2 hp)]
          rfl
        rw [he]
      · rename_i hp
        have ht : (∑ l ∈ Ico j n, B.coeff l) - B.read j (B.state j) =
            ∑ l ∈ Ico (j + 1) n, B.coeff l := by
          rw [sum_eq_sum_Ico_succ_bot hj, show B.read j (B.state j) = B.coeff j from rfl,
            Nat.add_sub_cancel_left]
        rw [B.next, ht, ih _ _ _ (by omega)]
        refine congrArg (acc + ·) (sum_congr rfl fun k hk ↦ ?_)
        rw [sum_eq_sum_Ico_succ_bot hj,
          ite_eq_right (h.down j hj i k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2 hp), zero_add]
    · rename_i hn
      rcases le_or_gt m i with hi | hi
      · simp [Ico_eq_empty_of_le hi]
      · have hj : n ≤ j := by omega
        simp [Ico_eq_empty_of_le hj]

/-- Count a weighted staircase in at most m + n steps. -/
def count (m n total : ℕ) : ℕ := sweep A B P m n (m + n) 0 0 (A.state 0) (B.state 0) total 0

theorem count_eq (h : Staircase P m n) {total : ℕ} (ht : total = ∑ l ∈ range n, B.coeff l) :
    count A B P m n total =
      ∑ k ∈ range m, ∑ l ∈ range n, if P k l then A.coeff k * B.coeff l else 0 := by
  rw [count, ht, range_eq_Ico, range_eq_Ico, sweep_spec _ _ _ h _ _ _ _ (by omega), zero_add]

end ManyBody.MonotoneSweep

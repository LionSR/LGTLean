/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Evaluating a double sum over a staircase region in linear time

Let `a_0, …, a_{m-1}` and `b_0, …, b_{n-1}` be natural numbers and let `P i j` be a decidable
relation that, in each row `i`, holds from some column on, and for which these columns move to the
right as `i` grows. The program `count` evaluates `∑_{i < m, j < n, P i j} a_i b_j` with at most
`m + n` evaluations of `P`. It starts at `(0, 0)` with `t = ∑_j b_j`. If `P i j` holds, it adds
`a_i t` and proceeds to the next row; otherwise it subtracts `b_j` from `t` and proceeds to the next
column.

The two sequences are given by states that are advanced by one step at a time (`Row`), so that they
need not be stored.

## Main definitions

* `ManyBody.MonotoneSweep.Row`: a sequence produced by successive states.
* `ManyBody.MonotoneSweep.Staircase`: the monotonicity of `P`.
* `ManyBody.MonotoneSweep.count`: the program.

## Main results

* `ManyBody.MonotoneSweep.count_eq`: its value is the double sum.
-/

open Finset

namespace ManyBody.MonotoneSweep

/-- A sequence of natural numbers that is read off from a state, which is advanced from the index
`i` to `i + 1`. -/
structure Row (σ : Type) where
  /-- The state at each index. The program uses only the first one. -/
  state : ℕ → σ
  /-- The step from the state at `i` to the state at `i + 1`. -/
  advance : ℕ → σ → σ
  /-- The term of the sequence at `i` as a function of the state. -/
  read : ℕ → σ → ℕ
  /-- Advancing the state at `i` gives the state at `i + 1`. -/
  next : ∀ i, advance i (state i) = state (i + 1)

variable {σ τ : Type} (A : Row σ) (B : Row τ) {m n : ℕ}
  (P : ℕ → ℕ → Prop) [DecidableRel P]

/-- The `i`-th term of the sequence. -/
def Row.coeff (a : Row σ) (i : ℕ) := a.read i (a.state i)

/-- For indices `i < m` and `j < n`, the relation `P i j` is preserved when `j` grows, and its
negation is preserved when `i` grows. -/
structure Staircase (P : ℕ → ℕ → Prop) (m n : ℕ) : Prop where
  /-- If `P i j` holds, it holds for all larger columns. -/
  right : ∀ i < m, ∀ j k, j ≤ k → k < n → P i j → P i k
  /-- If `P i j` fails, it fails for all larger rows. -/
  down : ∀ j < n, ∀ i k, i ≤ k → k < m → ¬P i j → ¬P k j

/-- The loop of the program with the arguments: number of remaining steps, current row `i` and
column `j`, states of the two sequences, sum of `b_l` over the remaining columns `l ≥ j`, and
accumulated result. -/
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

/-- The program for `∑_{i < m, j < n, P i j} a_i b_j`, with `total = ∑_{j < n} b_j` as an input. It
makes at most `m + n` steps. -/
def count (m n total : ℕ) : ℕ := sweep A B P m n (m + n) 0 0 (A.state 0) (B.state 0) total 0

/-- If `P` is a staircase for `m` rows and `n` columns and `total = ∑ l < n, b_l`, then `count`
returns `∑ k < m, ∑ l < n, if P k l then a_k * b_l else 0`. -/
theorem count_eq (h : Staircase P m n) {total : ℕ} (ht : total = ∑ l ∈ range n, B.coeff l) :
    count A B P m n total =
      ∑ k ∈ range m, ∑ l ∈ range n, if P k l then A.coeff k * B.coeff l else 0 := by
  rw [count, ht, range_eq_Ico, range_eq_Ico, sweep_spec _ _ _ h _ _ _ _ (by omega), zero_add]

end ManyBody.MonotoneSweep

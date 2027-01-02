/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.ExcitationStream
import LGTLean.Net.Elementary
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Rat

/-!
# An algorithm for the multiplicities of the energies at zero field

Let `b`, `J` be elements of a linearly ordered ring and let `ways q n k` be the natural numbers
`(n choose k) ((q - 1) ^ k + (-1) ^ k (q - 1))`. For the abelian gauge model on the `L × L` torus
with `q = |G|` and `n = L ^ 2`, the eigenvalue `e` at zero fields has the multiplicity

    ∑ {(k, l) | k b + l J = e}, ways q n k · ways q n l,    0 ≤ k, l ≤ n

(`LGT.AbelianFields.FourierTree.multiplicity`). This file computes such sums. For a property `p` of
energies that is inherited by smaller energies, `cumulative q n b J p` is the sum over all `(k, l)`
such that `k b + l J` has the property. Ordering `k b` increasingly and `l J` decreasingly, the
admissible pairs form a staircase, whose boundary is followed in at most `2 (n + 1)` steps. The
multiplicity of `e` is the difference of the counts for `≤ e` and `< e`.

The algorithm uses only additions, multiplications and comparisons in the ring, and can be executed
for integers and rational numbers. The signs of `b` and `J` are arbitrary.

## Main definitions

* `LGT.AbelianFields.FourierTree.cumulative`, `LGT.AbelianFields.FourierTree.levelCount`: the two
  counts.

## Main results

* `LGT.AbelianFields.FourierTree.cumulative_eq`, `LGT.AbelianFields.FourierTree.levelCount_eq`: they
  agree with the double sums.
-/

open Finset ManyBody ManyBody.MonotoneSweep

namespace LGT.AbelianFields.FourierTree

variable {A : Type*} [Ring A] [LinearOrder A] [IsStrictOrderedRing A]

/-- The count over a staircase: the sum of `ways q n k · ways q n l` over the pairs `k, l ≤ n` such
that `k b + l J` satisfies `p`, for a property `p` inherited by smaller elements. It is computed in
at most `2 (n + 1)` steps. -/
def cumulative (q n : ℕ) (b J : A) (p : A → Prop) [DecidablePred p] : ℕ :=
  let u := decide (b < 0)
  let v := decide (0 < J)
  MonotoneSweep.count (stream u q n) (stream v q n)
    (fun k l ↦ p (revIndex u n k * b + revIndex v n l * J)) (n + 1) (n + 1) (q ^ n)

/-- The sum of `ways q n k · ways q n l` over the pairs `k, l ≤ n` with `k b + l J = e`, computed as
a difference of two cumulative counts. -/
def levelCount (q n : ℕ) (b J e : A) : ℕ :=
  cumulative q n b J (· ≤ e) - cumulative q n b J (· < e)

private theorem increasing (b : A) (n : ℕ) :
    Monotone (fun i ↦ (revIndex (decide (b < 0)) n i : A) * b) := by
  intro i j hij
  by_cases hb : b < 0
  · simp only [revIndex, hb, decide_true, ↓reduceIte]
    exact mul_le_mul_of_nonpos_right (Nat.cast_le.2 (Nat.sub_le_sub_left hij n)) hb.le
  · simp only [revIndex, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) (le_of_not_gt hb)

private theorem decreasing (J : A) (n : ℕ) :
    Antitone (fun i ↦ (revIndex (decide (0 < J)) n i : A) * J) := by
  intro i j hij
  by_cases hJ : 0 < J
  · simp only [revIndex, hJ, decide_true, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le_sub_left hij n)) hJ.le
  · simp only [revIndex, hJ, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact mul_le_mul_of_nonpos_right (Nat.cast_le.2 hij) (le_of_not_gt hJ)

/-- If `∑ k ≤ n, ways q n k = q ^ n`, and `p y` implies `p x` for `x ≤ y`, then
`cumulative q n b J p` is the sum of `ways q n k · ways q n l` over the pairs `k, l ≤ n` for which
`p (k b + l J)` holds. -/
theorem cumulative_eq {q n : ℕ} (hs : ∑ k ∈ range (n + 1), ways q n k = q ^ n)
    (b J : A) (p : A → Prop) [DecidablePred p] (hp : ∀ x y, x ≤ y → p y → p x) :
    cumulative q n b J p =
      ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
        if p (k * b + l * J) then ways q n k * ways q n l else 0 := by
  let u := decide (b < 0)
  let v := decide (0 < J)
  let P := fun k l ↦ p (revIndex u n k * b + revIndex v n l * J)
  have h : Staircase P (n + 1) (n + 1) := by
    constructor
    · intro i _ j k hj _
      exact hp _ _ (add_le_add le_rfl (decreasing J n hj))
    · intro j _ i k hi _
      exact mt (hp _ _ (add_le_add (increasing b n hi) le_rfl))
  have ht : q ^ n = ∑ l ∈ range (n + 1), (stream v q n).coeff l :=
    hs.symm.trans (stream_sum v q n (fun _ x ↦ x)).symm
  refine (MonotoneSweep.count_eq (stream u q n) _ _ h ht).trans ?_
  have hr (k x : ℕ) := stream_sum v q n (fun l y ↦ if p (k * b + l * J) then x * y else 0)
  refine Eq.trans ?_ (stream_sum u q n (fun k x ↦ ∑ l ∈ range (n + 1),
    if p (k * b + l * J) then x * ways q n l else 0))
  exact sum_congr rfl fun i _ ↦ hr (revIndex u n i) ((stream u q n).coeff i)

/-- If `∑ k ≤ n, ways q n k = q ^ n`, then `levelCount q n b J e` is the sum of
`ways q n k · ways q n l` over the pairs `k, l ≤ n` with `k b + l J = e`. -/
theorem levelCount_eq {q n : ℕ} (hs : ∑ k ∈ range (n + 1), ways q n k = q ^ n)
    (b J e : A) :
    levelCount q n b J e =
      ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
        if k * b + l * J = e then ways q n k * ways q n l else 0 := by
  rw [levelCount, cumulative_eq hs _ _ _ (fun _ _ h h' ↦ h.trans h'),
    cumulative_eq hs _ _ _ (fun _ _ h h' ↦ h.trans_lt h')]
  apply Nat.sub_eq_of_eq_add
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rcases lt_trichotomy (k * b + l * J) e with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.ne', h.not_gt]

end LGT.AbelianFields.FourierTree

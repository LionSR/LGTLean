/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.FourTerms
import Mathlib.Algebra.Order.Ring.Basic

/-!
# A criterion for a positive kernel vector of a four-term system

Let `coefficient w N` be the kernel vector of the `N` equations
`a i z (i-1) + b i z i = c i z (i+1) + d i z (i+2)`, over a linearly ordered commutative ring.
Suppose that `a i, d i ≥ 0`, that `b i, c i > 0`, and that for consecutive rows

  `a (i+1) * d i < c (i+1) * b i`.

These conditions are the structure `Dominates w N`. Then all coordinates `coefficient w N i`,
`0 ≤ i ≤ N`, are strictly positive (`Dominates.positive`). The proof shows by induction that the
numbers carried in the two passes over the rows are nonnegative, and that their first components
are positive.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {w : ℕ → Row R} {N : ℕ}

/-- The coefficients of the `N` rows satisfy `a, d ≥ 0` and `b, c > 0`, and in consecutive rows the
product of the inner coefficients exceeds that of the outer ones. -/
structure Dominates (w : ℕ → Row R) (N : ℕ) : Prop where
  /-- The coefficients `a i` are nonnegative. -/
  a : ∀ i, i < N → 0 ≤ (w i).a
  /-- The coefficients `b i` are positive. -/
  b : ∀ i, i < N → 0 < (w i).b
  /-- The coefficients `c i` are positive. -/
  c : ∀ i, i < N → 0 < (w i).c
  /-- The coefficients `d i` are nonnegative. -/
  d : ∀ i, i < N → 0 ≤ (w i).d
  /-- The comparison of the inner with the outer coefficients of rows `i` and `i + 1`. -/
  gap : ∀ i, i + 1 < N → (w (i + 1)).a * (w i).d < (w (i + 1)).c * (w i).b

namespace Dominates

variable (h : Dominates w N)
include h

omit [IsStrictOrderedRing R] in
/-- The conditions are symmetric under reversal of the system. -/
theorem reversed : Dominates (reverse w N) N where
  a _ _ := h.d _ (by omega)
  b _ _ := h.c _ (by omega)
  c _ _ := h.b _ (by omega)
  d _ _ := h.a _ (by omega)
  gap i hi := by
    have e := h.gap (N - 1 - (i + 1)) (by omega)
    rw [show N - 1 - (i + 1) + 1 = N - 1 - i by omega] at e
    simp only [reverse, Row.flip]
    rwa [mul_comm, mul_comm (w _).b]

/-- The numbers of the pass from the left are nonnegative, with `p > 0`, and `q > 0` after the
first row. -/
theorem forward (i : ℕ) (hi : i ≤ N) :
    0 < (left w i).p ∧ 0 ≤ (left w i).q ∧ 0 ≤ (left w i).r ∧
      (0 < i → 0 < (left w i).q) := by
  induction i using Nat.strong_induction_on
  rename_i i ih
  cases i with
  | zero => simp [left]
  | succ i =>
    obtain ⟨hp, hq, -, -⟩ := ih i (by omega) (by omega)
    have hu : 0 < (left w (i + 1)).q := by
      rw [left]
      simp only [Row.step]
      apply sub_pos.mpr
      cases i with
      | zero =>
        simp only [left, mul_zero, mul_one]
        exact h.c _ hi
      | succ j =>
        obtain ⟨hprev, hprevq, -⟩ := ih j (by omega) (by omega)
        simp only [left, Row.step]
        rw [← mul_assoc]
        refine (mul_lt_mul_of_pos_right (h.gap j hi) hprev).trans_le ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg (h.a j (by omega)) hprevq)) (h.c _ hi).le
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos (h.b _ hi) hp)
      (mul_nonneg (h.a _ hi) hq), hu.le, mul_nonneg (h.d _ hi) hp.le, fun _ ↦ hu⟩

/-- Under the conditions `Dominates w N`, all coordinates of the kernel vector are positive. -/
theorem positive (i : ℕ) (hi : i ≤ N) : 0 < coefficient w N i := by
  rcases hi.eq_or_lt with rfl | ht
  · rw [coefficient, cut, right_last]
    simpa using (h.forward i le_rfl).1
  rw [before w N ht]
  obtain ⟨-, -, hr, hq⟩ := h.forward (i + 1) ht
  obtain ⟨hp, ht', -⟩ := h.reversed.forward (N - (i + 1)) (Nat.sub_le _ _)
  exact add_pos_of_pos_of_nonneg (mul_pos (hq (Nat.succ_pos _)) hp) (mul_nonneg hr ht')

end Dominates

end ManyBody.FourTerm

end

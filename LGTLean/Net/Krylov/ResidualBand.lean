/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A weighted estimate on the two shifts of a three-term relation

Both the ordinary row sums and the transposed row sums after
a positive change of scale are bounded by 2R. The direction
of the shifts is important at the endpoints.

Move these norm estimates to QICLean once the vertex application
has settled.
-/

open Finset

noncomputable section

namespace ManyBody.ThreeTerm

/-- A two-sided bound on the neighboring coefficients. -/
structure ResidualBand (N : ℕ) (a b x : ℕ → ℝ) (R : ℝ) : Prop where
  pos : ∀ i, i ≤ N → 0 < x i
  nn : 0 ≤ R
  left : a 0 = 0
  right : b N = 0
  down : ∀ i, i ≤ N → 0 ≤ a i ∧ a i ≤ R
  up : ∀ i, i ≤ N → 0 ≤ b i ∧ b i ≤ R
  prev : ∀ i, i < N → a (i + 1) * x (i + 1) ≤ R * x i
  next : ∀ i, i < N → b i * x i ≤ R * x (i + 1)

namespace ResidualBand

variable {N i : ℕ} {a b x : ℕ → ℝ} {R : ℝ} (h : ResidualBand N a b x R)

include h

theorem left_nn (hi : i ≤ N) (f : ℕ → ℝ) (hf : ∀ j, j ≤ N → 0 ≤ f j) :
    0 ≤ a i * f (i - 1) := mul_nonneg (h.down _ hi).1 (hf _ (by omega))

theorem right_nn (hi : i ≤ N) (f : ℕ → ℝ) (hf : ∀ j, j ≤ N → 0 ≤ f j) :
    0 ≤ b i * f (i + 1) := by
  rcases hi.eq_or_lt with rfl | ht
  · rw [h.right, zero_mul]
  · exact mul_nonneg (h.up _ hi).1 (hf _ ht)

theorem shift_sum (f : ℕ → ℝ) (hf : ∀ i, i ≤ N → 0 ≤ f i) :
    ∑ i ∈ range (N + 1), x i * (a i * f (i - 1) + b i * f (i + 1)) ≤
      2 * R * ∑ i ∈ range (N + 1), x i * f i := by
  have hl : ∑ i ∈ range (N + 1), x i * (a i * f (i - 1)) ≤
      R * ∑ i ∈ range (N + 1), x i * f i := by
    rw [sum_range_succ', h.left, zero_mul, mul_zero, add_zero]
    conv_rhs => rw [sum_range_succ, mul_add, mul_sum]
    apply le_add_of_le_of_nonneg _ (mul_nonneg h.nn (mul_nonneg (h.pos _ le_rfl).le (hf _ le_rfl)))
    apply sum_le_sum
    intro i hi
    have hu := mem_range.mp hi
    rw [Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc, mul_comm (x _)]
    exact mul_le_mul_of_nonneg_right (h.prev _ hu) (hf _ hu.le)
  have hr : ∑ i ∈ range (N + 1), x i * (b i * f (i + 1)) ≤
      R * ∑ i ∈ range (N + 1), x i * f i := by
    rw [sum_range_succ, h.right, zero_mul, mul_zero, add_zero]
    conv_rhs => rw [sum_range_succ', mul_add, mul_sum]
    apply le_add_of_le_of_nonneg _
      (mul_nonneg h.nn (mul_nonneg (h.pos _ (by omega)).le (hf _ (by omega))))
    apply sum_le_sum
    intro i hi
    have hu := mem_range.mp hi
    rw [← mul_assoc, ← mul_assoc, mul_comm (x _)]
    exact mul_le_mul_of_nonneg_right (h.next _ hu) (hf _ hu)
  simp only [mul_add, sum_add_distrib]
  linarith only [hl, hr]

end ResidualBand

end ManyBody.ThreeTerm

end

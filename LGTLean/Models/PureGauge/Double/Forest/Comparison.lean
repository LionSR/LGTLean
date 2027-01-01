/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Budget

/-!
# Counting forest rectangles against obstruction tiles

A spacing of `C` obstruction widths leaves at most one incomplete
rectangle in each direction. One remaining rectangle costs zero
defects. All costs are independent of the circumference.
-/

open Finset LGT.QuantumDouble.TreeRegisters

namespace LGT.QuantumDouble.Forest

variable {L r C t d a n k : ℕ}

/-- A sufficient new depth to attain `C` times the obstruction width. -/
def overhead (C d : ℕ) := 2 * (C * (24 * d + 5) + 1)

theorem overhead_two (C d : ℕ) : 2 ≤ overhead C d := by unfold overhead; omega

theorem spacing_overhead (ht : 0 < t) (C d : ℕ) :
    C * (8 * (t * d) + 5) ≤ spacing t (overhead C d) := by
  rw [spacing, overhead, Nat.mul_div_cancel_left _ (by decide)]
  split
  next h =>
    subst t
    rw [one_mul, Nat.add_sub_cancel]
    exact (Nat.mul_le_mul_left _ (by omega : 8 * d + 5 ≤ 24 * d + 5)).trans (le_max_right ..)
  have h₁ : t ≤ 3 * cellSide t := by unfold cellSide; omega
  have h₂ := Nat.mul_le_mul_right d h₁
  have h₃ : 8 * (t * d) + 5 ≤ cellSide t * (24 * d + 5) := by
    have := side_pos t
    rw [Nat.mul_assoc] at h₂
    rw [mul_add, mul_left_comm (cellSide t) 24 d, mul_comm (cellSide t) 5]
    omega
  refine (Nat.mul_le_mul_left C h₃).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem compare_chunks (h : C * a ≤ r) (ha : 0 < a) :
    C * ((L - 1) / r) ≤ L / a := by
  rw [Nat.le_div_iff_mul_le ha, mul_comm C, mul_assoc]
  exact (Nat.mul_le_mul_left _ h).trans ((Nat.div_mul_le_self ..).trans (Nat.sub_le ..))

/-- For a nonsingleton grid, `(n+1)² ≤ (2n)²`. The formulation
also handles an exact ground state on a single rectangle. -/
theorem compare_area (h : 2 * C * a ≤ r) (ha : 0 < a) :
    C ^ 2 * (chunks L r ^ 2 - 1) ≤ (L / a) ^ 2 := by
  have hm := compare_chunks (L := L) h ha
  let m := (L - 1) / r
  have hs : chunks L r ^ 2 - 1 ≤ (2 * m) ^ 2 := by
    change (m + 1) ^ 2 - 1 ≤ _
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    exact (Nat.sub_le ..).trans (Nat.pow_le_pow_left (by omega) _)
  rw [mul_comm 2 C, mul_assoc] at hm
  refine (Nat.mul_le_mul_left _ hs).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hm _

theorem compare_median (h : 4 * a ≤ r) (ha : 0 < a) (hk : (L / a) ^ 2 < 4 * (k + 1)) :
    chunks L r ^ 2 ≤ 1 ∨ chunks L r ^ 2 ≤ k := by
  have hm := compare_chunks (L := L) h ha
  let m := (L - 1) / r
  change (m + 1) ^ 2 ≤ 1 ∨ (m + 1) ^ 2 ≤ k
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  have hh : 4 * (m + 1) ^ 2 ≤ (L / a) ^ 2 := by
    rw [show 4 = 2 ^ 2 by decide, ← mul_pow]
    exact Nat.pow_le_pow_left (by change 4 * m ≤ _ at hm; omega) _
  right
  omega

end LGT.QuantumDouble.Forest

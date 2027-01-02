/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Budget

/-!
# Comparison of the number of rectangles with the number of tiles in the lower bounds

The lower bounds for circuits of depth `d` with gates of diameter `t` on the `L × L` torus contain
the number `⌊L / a⌋ ^ 2` of tiles of side `a = 8 t d + 5` (`LGT.QuantumDouble.Annular.areaCount`).
The circuits built with a forest give states whose energy and weight in the ground space are
controlled by the number `chunks L r ^ 2` of rectangles of side `r`, where
`chunks L r = (L - 1) / r + 1`. This file contains the inequalities between natural numbers that
relate the two.

* A circuit of depth `overhead C d = 2 (C (24 d + 5) + 1)` and range `t` allows rectangles of side
  at least `C (8 t d + 5)`.
* If `2 C a ≤ r`, then `C ^ 2 (chunks L r ^ 2 - 1) ≤ ⌊L / a⌋ ^ 2`.
* If `4 a ≤ r` and `⌊L / a⌋ ^ 2 < 4 (k + 1)`, then `chunks L r ^ 2` is at most `1` or at most `k`.

The number `1` is treated separately because one rectangle gives an exact ground state.

## Main definitions

* `LGT.QuantumDouble.Forest.overhead`.

## Main results

* `LGT.QuantumDouble.Forest.spacing_overhead`, `LGT.QuantumDouble.Forest.compare_area`,
  `LGT.QuantumDouble.Forest.compare_median`.
-/

open Finset LGT.QuantumDouble.TreeRegisters

namespace LGT.QuantumDouble.Forest

variable {L r C t d a n k : ℕ}

/-- The depth `2 (C (24 d + 5) + 1)`, for which the rectangles have at least `C` times the side
of the tiles in the lower bound for depth `d`. -/
def overhead (C d : ℕ) := 2 * (C * (24 * d + 5) + 1)

/-- The depth `overhead C d` is at least `2`. -/
theorem overhead_two (C d : ℕ) : 2 ≤ overhead C d := by unfold overhead; omega

/-- For `t ≥ 1` the side of the rectangles for circuits of depth `overhead C d` and range `t` is at
least `C (8 t d + 5)`. -/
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

/-- If `C a ≤ r` and `a > 0`, then `C ⌊(L - 1) / r⌋ ≤ ⌊L / a⌋`. -/
theorem compare_chunks (h : C * a ≤ r) (ha : 0 < a) :
    C * ((L - 1) / r) ≤ L / a := by
  rw [Nat.le_div_iff_mul_le ha, mul_comm C, mul_assoc]
  exact (Nat.mul_le_mul_left _ h).trans ((Nat.div_mul_le_self ..).trans (Nat.sub_le ..))

/-- If `2 C a ≤ r` and `a > 0`, then `C ^ 2 (chunks L r ^ 2 - 1) ≤ ⌊L / a⌋ ^ 2`. -/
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

/-- If `4 a ≤ r`, `a > 0` and `⌊L / a⌋ ^ 2 < 4 (k + 1)`, then the number `chunks L r ^ 2` of
rectangles is at most `1` or at most `k`. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Comparison
import Mathlib.Data.Nat.Sqrt

/-!
# Inequalities between powers of `2 / 3`, `5 / 6`, `1 / 2` and `1 / q`

The lower bounds for circuits on the torus give probabilities at most `2 ^ k * (5 / 6) ^ a` or
`(2 / 3) ^ a`, where `a` is a number of tiles. Two elementary consequences are used to compare them
with the states prepared by explicit circuits.

* If `2 ^ (-(n + 1)) ≤ 2 ^ k * (5 / 6) ^ a`, then `a < 4 (k + n + 1)`.
* Let `q ≥ 1` and `m = ⌊√(2 ⌈log₂ q⌉)⌋ + 1`. Then `(2 / 3) ^ (m ^ 2) ≤ 1 / q`, and hence
  `(2 / 3) ^ a ≤ q ^ (-n)` if `m ^ 2 n ≤ a`.

## Main definitions

* `LGT.QuantumDouble.Forest.radix`: the number `m`.

## Main results

* `LGT.QuantumDouble.Forest.half_bound`, `LGT.QuantumDouble.Forest.attenuate`.
-/

open Finset LGT.QuantumDouble.TreeRegisters

namespace LGT.QuantumDouble.Forest

variable {L r C t d a n k : ℕ}

/-- If `2 ^ (-(n + 1)) ≤ 2 ^ k * (5 / 6) ^ a`, then `a < 4 (k + n + 1)`. -/
theorem half_bound (h : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 2 ^ k * (5 / 6) ^ a) :
    a < 4 * (k + n + 1) := by
  by_contra! hh
  have he : (5 / 6 : ℝ) ^ a < (2 : ℝ)⁻¹ ^ (k + n + 1) := by
    refine lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh) ?_
    rw [pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
  have ht := h.trans_lt (mul_lt_mul_of_pos_left he (by positivity))
  rw [add_assoc, pow_add _ k, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_pow, one_mul] at ht
  exact lt_irrefl _ ht

/-- The number `⌊√(2 ⌈log₂ q⌉)⌋ + 1`, whose square is at least `2 log₂ q`. -/
def radix (q : ℕ) := Nat.sqrt (2 * Nat.clog 2 q) + 1

/-- For `q ≥ 1` and `m = radix q` one has `(2 / 3) ^ (m ^ 2) ≤ 1 / q`. -/
theorem radix_bound {q : ℕ} (hq : 0 < q) :
    (2 / 3 : ℝ) ^ (radix q ^ 2) ≤ (q : ℝ)⁻¹ := by
  have he : 2 * Nat.clog 2 q ≤ radix q ^ 2 := (Nat.lt_succ_sqrt' _).le
  refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) he).trans ?_
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 / 3 : ℝ) ^ 2 ≤ 2⁻¹)
    (Nat.clog 2 q)).trans ?_
  rw [inv_pow]
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) q

/-- If `q ≥ 1` and `radix q ^ 2 * n ≤ a`, then `(2 / 3) ^ a ≤ q ^ (-n)`. -/
theorem attenuate {q : ℕ} (hq : 0 < q) (h : radix q ^ 2 * n ≤ a) :
    (2 / 3 : ℝ) ^ a ≤ (q : ℝ)⁻¹ ^ n := by
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (radix_bound hq) _

end LGT.QuantumDouble.Forest

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.SegmentCost
import Mathlib.Tactic.IntervalCases

/-!
# An explicit bound on the cost of the bisection

The bisection for the maximum of a positive solution of a four-term system with `n + 2` unknowns
uses `⌈log₂ (n+1)⌉` comparisons, each with a local system of at most
`comparisonSize n = min (n + 2) (2 ⌈log₇ (n+1)⌉ + 2)` unknowns. The product is of order `(log n)²`.
For use in a bound valid for every `n` it is estimated here by `10 √(n+1)` (`search_bound`).
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

private theorem growth (k : ℕ) (hk : 5 ≤ k) :
    ((k + 1) * (k + 1 + 3)) ^ 2 ≤ 2 * (k * (k + 3)) ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

private theorem budget (a : ℕ) : (a * (a + 3)) ^ 2 ≤ 50 * 2 ^ a := by
  induction a with
  | zero => decide
  | succ k ih =>
    by_cases hk : 5 ≤ k
    · exact (growth k hk).trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by rw [pow_succ]; ring))
    · interval_cases k <;> decide

private theorem comparison_bound (n : ℕ) :
    comparisonSize n ≤ Nat.clog 2 (n + 1) + 3 := by
  let a := Nat.clog 2 (n + 1)
  have hb : Nat.clog 7 (n + 1) ≤ (a + 1) / 2 := by
    apply Nat.clog_le_of_le_pow
    calc
      n + 1 ≤ 2 ^ a := Nat.le_pow_clog (by decide) _
      _ ≤ 2 ^ (2 * ((a + 1) / 2)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 7 ^ ((a + 1) / 2) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  exact (min_le_right _ _).trans (by dsimp only [a] at hb; omega)

private theorem power_bound (n : ℕ) : 2 ^ Nat.clog 2 (n + 1) ≤ 2 * (n + 1) := by
  by_cases h : 1 < n + 1
  · have hp := Nat.clog_pos (by decide : 1 < 2) h
    have he := Nat.pow_pred_clog_lt_self 2 h
    calc
      _ = 2 ^ (Nat.clog 2 (n + 1)).pred * 2 := by
        rw [← pow_succ]
        exact congrArg (fun e ↦ 2 ^ e) (Nat.succ_pred_eq_of_pos hp).symm
      _ ≤ _ := by omega
  · rw [show n = 0 by omega]; decide

/-- The comparisons of the bisection use local systems with together at most `10 √(n+1)`
unknowns. -/
theorem search_bound (n : ℕ) :
    (Nat.clog 2 (n + 1) * comparisonSize n : ℝ) ≤ 10 * Real.sqrt (n + 1) := by
  have h : (Nat.clog 2 (n + 1) * comparisonSize n) ^ 2 ≤ 100 * (n + 1) := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (comparison_bound n)) 2).trans ?_
    exact (budget _).trans ((Nat.mul_le_mul_left 50 (power_bound n)).trans_eq (by ring))
  have hh : (Nat.clog 2 (n + 1) * comparisonSize n : ℝ) ^ 2 ≤ 100 * (n + 1 : ℝ) := by
    exact_mod_cast h
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow (10 : ℝ), Real.sq_sqrt (by positivity)]
  norm_num
  exact hh

end RatioData

end ManyBody.FourTerm

end

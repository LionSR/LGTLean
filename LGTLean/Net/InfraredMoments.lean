/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An infrared estimate using two sum rules

Write `X(k)` for a structure factor and `Y(k)` for a second energy moment,
scaled so that both sum to `N²`. Suppose the first moment `M` is independent
of momentum. Cauchy–Schwarz gives `M² ≤ X(k) Y(k)`. Suppose also that the
infrared bound gives `a (ω(k) X(k))² ≤ b N M`.

One can eliminate `M` without bounding it by `N`. Multiply Cauchy–Schwarz
by `ω(k)` and sum. With `p = max ω(k) X(k)` this gives
`M² ∑ ω ≤ p N²`. Thus `a² p³ ∑ ω ≤ b² N⁴`. In particular the **mean
frequency** bounds the coefficient of the **reciprocal frequency** in
the estimate of the fluctuations away from the zero mode.

This finite sum argument is used in Section 1 of
`docs/conjectures/z2_phase_diagram.md`. It belongs with the infrared
bounds when the moment estimates move to QICLean.
-/

open Finset

noncomputable section

namespace LGT.Infrared

variable {K : Type*} [Fintype K] {ω X Y : K → ℝ} {M N a b c : ℝ}

/-- The first moment and the second sum rule sharpen the coefficient in
the infrared estimate. No lower bound on the nonzero frequencies is required. -/
theorem frequency_mul_le
    (hw : ∀ i, 0 ≤ ω i) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i)
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hYsum : ∑ i, Y i = N ^ 2)
    (hcs : ∀ i, M ^ 2 ≤ X i * Y i)
    (hir : ∀ i, a * (ω i * X i) ^ 2 ≤ b * N * M)
    (hc : 0 ≤ c) (hbound : b ^ 2 * N ≤ a ^ 2 * c ^ 3 * ∑ i, ω i) (i : K) :
    ω i * X i ≤ c * N := by
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun k ↦ ω k * X k) ⟨i, mem_univ i⟩
  let p := ω j * X j
  have hp : 0 ≤ p := mul_nonneg (hw j) (hX j)
  have he : M ^ 2 * ∑ k, ω k ≤ p * N ^ 2 := by
    rw [← hYsum, mul_sum, mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [mul_comm (M ^ 2)]
    exact (mul_le_mul_of_nonneg_left (hcs k) (hw k)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (hj k (mem_univ _)) (hY k)))
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ a * p ^ 2) (hir j) 2
  have hw' : 0 ≤ ∑ k, ω k := sum_nonneg fun k _ ↦ hw k
  have h : b ^ 2 * N * p ^ 4 ≤ (b ^ 2 * N ^ 4 * p) * c ^ 3 := by
    calc
      _ ≤ a ^ 2 * c ^ 3 * (∑ k, ω k) * p ^ 4 :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = (a * p ^ 2) ^ 2 * (∑ k, ω k) * c ^ 3 := by ring
      _ ≤ (b * N * M) ^ 2 * (∑ k, ω k) * c ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hw') (by positivity)
      _ = (M ^ 2 * ∑ k, ω k) * ((b * N) ^ 2 * c ^ 3) := by ring
      _ ≤ p * N ^ 2 * ((b * N) ^ 2 * c ^ 3) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  refine (hj i (mem_univ _)).trans ?_
  change p ≤ c * N
  by_contra! hlt
  have hp' : 0 < p := (by positivity : 0 ≤ c * N).trans_lt hlt
  have ht' := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0))
    (by positivity : 0 < b ^ 2 * N * p)
  linarith

/-- After the two sum rules, the reciprocal frequencies measure how much
weight can be carried away from the distinguished mode. -/
theorem sum_le_zero_mode_add [Zero K] (hw0 : ω 0 = 0) (hw : ∀ i, i ≠ 0 → 0 < ω i)
    (hXsum : ∑ i, X i = N ^ 2) (h : ∀ i, ω i * X i ≤ c * N) :
    N ^ 2 ≤ X 0 + c * N * ∑ i, (ω i)⁻¹ := by
  classical
  rw [← hXsum, mul_sum, ← add_sum_erase univ X (mem_univ 0)]
  have he : ∀ i ∈ univ.erase 0, X i ≤ c * N * (ω i)⁻¹ := by
    intro i hi
    rw [← div_eq_mul_inv, le_div_iff₀ (hw _ (ne_of_mem_erase hi)), mul_comm]
    exact h i
  have h0 : 0 ≤ c * N * (ω 0)⁻¹ := by
    simp [hw0]
  rw [← add_sum_erase univ (fun i ↦ c * N * (ω i)⁻¹) (mem_univ 0)]
  exact add_le_add le_rfl ((sum_le_sum he).trans (le_add_of_nonneg_left h0))

end LGT.Infrared

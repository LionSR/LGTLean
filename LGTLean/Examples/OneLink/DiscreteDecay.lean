/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A discrete maximum principle with exponential decay

Let `λ > 1`, `η, B ≥ 0`, and let real numbers `u_0, …, u_M` satisfy `u_0 ≤ 0`, `u_M ≤ B` and

    2 λ u_n ≤ u_{n+1} + u_{n-1} + η    for 0 < n < M.

Then `u_n ≤ η / (2 (λ - 1)) + B λ^n / λ^M` for `n ≤ M`.

The right side `v_n` satisfies the reversed inequality `2 λ v_n ≥ v_{n+1} + v_{n-1} + η`, because
`2 λ² ≥ λ² + 1`. At a positive maximum of `u_n - v_n` the two inequalities contradict each other.

## Main results

* `LGT.OneLink.le_of_two_mul_le`.
-/

open Finset

namespace LGT.OneLink

/-- Let `λ > 1`, `η, B ≥ 0`, `u_0 ≤ 0`, `u_M ≤ B`, and `2 λ u_n ≤ u_{n+1} + u_{n-1} + η` for
`0 < n < M`. Then `u_n ≤ η / (2 (λ - 1)) + B λ^n / λ^M` for all `n ≤ M`. -/
theorem le_of_two_mul_le {u : ℕ → ℝ} {lam η B : ℝ} {M : ℕ} (hl : 1 < lam) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (h0 : u 0 ≤ 0) (hM : u M ≤ B)
    (h : ∀ n, n + 1 < M → 2 * lam * u (n + 1) ≤ u (n + 2) + u n + η) {n : ℕ} (hn : n ≤ M) :
    u n ≤ η / (2 * (lam - 1)) + B * (lam ^ n / lam ^ M) := by
  have hl0 : 0 < lam := one_pos.trans hl
  have hl1 : 0 < lam - 1 := sub_pos.2 hl
  set E := η / (2 * (lam - 1)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hEη : 2 * lam * E = 2 * E + η := by rw [hE]; field_simp; ring
  let v : ℕ → ℝ := fun n ↦ E + B * (lam ^ n / lam ^ M)
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range (M + 1)) (fun k ↦ u k - v k)
    ⟨n, mem_range.2 (Nat.lt_succ_of_le hn)⟩
  have hm' : m ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hm)
  suffices hd : u m - v m ≤ 0 by
    have := hmax n (mem_range.2 (Nat.lt_succ_of_le hn))
    simp only [v] at this hd
    linarith
  by_contra hd
  rw [not_le] at hd
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have : 0 ≤ v 0 := by positivity
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rcases eq_or_lt_of_le hm' with hk | hk
  · have : B ≤ v (k + 1) := by
      simp only [v]
      rw [show k + 1 = M from hk, div_self (pow_pos hl0 M).ne']
      linarith
    rw [show k.succ = k + 1 from rfl] at hd
    rw [show k + 1 = M from hk] at hd this
    linarith
  · have h1 := h k hk
    have h2 := hmax (k + 2) (mem_range.2 (by omega))
    have h3 := hmax k (mem_range.2 (by omega))
    have hv : v (k + 2) + v k + η ≤ 2 * lam * v (k + 1) := by
      have hw : 0 ≤ B * (lam ^ k / lam ^ M) := by positivity
      have e1 : v (k + 2) = E + lam ^ 2 * (B * (lam ^ k / lam ^ M)) := by
        simp only [v]; rw [pow_add]; ring
      have e2 : v (k + 1) = E + lam * (B * (lam ^ k / lam ^ M)) := by
        simp only [v]; rw [pow_add]; ring
      have e3 : v k = E + B * (lam ^ k / lam ^ M) := rfl
      rw [e1, e2, e3]
      nlinarith [mul_nonneg hw (mul_pos hl1 (by linarith : 0 < lam + 1)).le]
    change 0 < u (k + 1) - v (k + 1) at hd
    change u (k + 2) - v (k + 2) ≤ u (k + 1) - v (k + 1) at h2
    change u k - v k ≤ u (k + 1) - v (k + 1) at h3
    nlinarith

end LGT.OneLink

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.SafeRatio
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Approximating a decreasing sequence by rounded multiplication

Let `x 0, …, x N` be positive and decreasing from index `1` on, and let `r i` be lower bounds of the
ratios `x (i+1) / x i` with relative error at most `2e` (`Lower`). Starting from a real number `A`,
compute

  `y 0 = A`,  `y (i+1) = ⌊r i * y i⌋`.

With the scale `β = x 0 / A`, and if `0 < A ≤ S` and `r 0 * A ≤ S`, all values satisfy `y k ≤ S`,
and

  `0 ≤ x k - β * y k ≤ 2 k e x k + k β`.

Thus the relative error grows linearly with the number of steps, and each rounding costs at most one
unit `β`. The first ratio may be large, since `x` may increase at the first step; only the product
`r 0 * A` is bounded. If the first value is also rounded, the additive error is `(k + 1) β`.

## Main definitions

* `ManyBody.LogConcavity.carry`: the sequence `y`.
* `ManyBody.LogConcavity.March`: the hypotheses on `x`, `r`, `A`, `S`.

## Main results

* `ManyBody.LogConcavity.March.bound`, `ManyBody.LogConcavity.March.deficit`: the estimates above.
* `ManyBody.LogConcavity.March.rounded`: the estimates for the integer parts.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- The sequence `y 0 = A`, `y (i+1) = ⌊r i * y i⌋`. -/
def carry (A : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => A
  | j + 1 => ⌊r j * carry A r j⌋₊

variable {N k S : ℕ} {x r : ℕ → ℝ} {e β A : ℝ}

/-- The hypotheses for approximating `x 0, …, x N` by `β` times the sequence `carry A r` with
values at most `S`. -/
structure March (N S : ℕ) (e β A : ℝ) (x r : ℕ → ℝ) : Prop where
  /-- The sequence `x` is positive. -/
  pos : ∀ i, i ≤ N → 0 < x i
  /-- The sequence `x` decreases from index `1` on. -/
  falls : ∀ i, 0 < i → i < N → x (i + 1) ≤ x i
  /-- The number `r i` is a lower bound of `x (i+1) / x i` with relative error at most `2e`. -/
  step : ∀ i, i < N → Lower e (x i) (x (i + 1)) (r i)
  /-- The starting value represents `x 0` exactly in units of `β`. -/
  seed : β * A = x 0
  /-- The starting value is at most `S`. -/
  small : A ≤ S
  /-- The value before rounding in the first step is at most `S`. -/
  first : 0 < N → r 0 * A ≤ S
  /-- The unit `β` is positive. -/
  scale : 0 < β
  /-- The number `e` is nonnegative. -/
  nn : 0 ≤ e

namespace March

variable (h : March N S e β A x r)

include h

/-- The starting value is positive. -/
theorem pos_seed : 0 < A := pos_of_mul_pos_right (h.seed.symm ▸ h.pos 0 (by omega)) h.scale.le

/-- The computed values lie in `[0, S]`, and `β` times the `k`th value does not exceed `x k`. -/
theorem bound (hk : k ≤ N) :
    0 ≤ carry A r k ∧ carry A r k ≤ S ∧ β * carry A r k ≤ x k := by
  induction k with
  | zero => exact ⟨h.pos_seed.le, h.small, h.seed.le⟩
  | succ k ih =>
    obtain ⟨hp, hq, hu⟩ := ih (by omega)
    have hl := h.step k hk
    have hf := Nat.floor_le (mul_nonneg hl.nn hp)
    rw [carry]
    refine ⟨by positivity, hf.trans ?_, (mul_le_mul_of_nonneg_left hf h.scale.le).trans ?_⟩
    · cases k with
      | zero => exact h.first hk
      | succ k => exact (mul_le_of_le_one_left hp
          (hl.le_one (h.pos _ (by omega)) (h.falls _ (by omega) hk))).trans hq
    · rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hu hl.nn).trans hl.upper

private theorem move (hk : k < N) (hd :
    x k - β * carry A r k ≤ 2 * k * e * x k + k * β) :
    x (k + 1) - β * carry A r (k + 1) ≤ 2 * (k + 1 : ℕ) * e * x (k + 1) + (k + 1 : ℕ) * β := by
  have hl := h.step k hk
  have hc : r k * (k * β) ≤ k * β := by
    by_cases hz : k = 0
    · simp [hz]
    · exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) h.scale.le)
        (hl.le_one (h.pos _ hk.le) (h.falls _ (by omega) hk))
  have he := h.nn
  have hu := mul_le_mul_of_nonneg_left hl.upper (show 0 ≤ 2 * k * e by positivity)
  have hf := mul_le_mul_of_nonneg_left
    (Nat.lt_floor_add_one (r k * carry A r k)).le h.scale.le
  rw [carry]
  push_cast
  linarith only [hl.lower, mul_le_mul_of_nonneg_left hd hl.nn, hu, hf, hc]

/-- The `k`th value, in units of `β`, falls short of `x k` by at most `2 k e x k + k β`. -/
theorem deficit (hk : k ≤ N) :
    x k - β * carry A r k ≤ 2 * k * e * x k + k * β := by
  induction k with
  | zero => simp [carry, h.seed]
  | succ k ih => exact h.move hk (ih (by omega))

/-- The integer parts of the computed values, including the first one, are at most `S`, and in
units of `β` they fall short of `x k` by at most `2 k e x k + (k + 1) β`. -/
theorem rounded (hk : k ≤ N) :
    ⌊carry A r k⌋₊ ≤ S ∧ β * ⌊carry A r k⌋₊ ≤ x k ∧
    x k - β * ⌊carry A r k⌋₊ ≤ 2 * k * e * x k + (k + 1) * β := by
  obtain ⟨hp, hq, hr⟩ := h.bound hk
  have hf := Nat.lt_floor_add_one (carry A r k)
  exact ⟨Nat.floor_le_of_le hq, (mul_le_mul_of_nonneg_left (Nat.floor_le hp) h.scale.le).trans hr,
    by linarith only [h.deficit hk, mul_le_mul_of_nonneg_left hf.le h.scale.le]⟩

end March

end ManyBody.LogConcavity

end

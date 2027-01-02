/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.SafeRatio
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Fixed-precision propagation away from a near maximum

The first ratio can be arbitrarily large. Keep the seed rational
for exactly one step, then carry only a bounded integer.
No condition is needed on the smallest retained coefficient.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- The initial seed can be fractional, all further entries are integers. -/
def carry (A : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => A
  | j + 1 => ⌊r j * carry A r j⌋₊

variable {N k S : ℕ} {x r : ℕ → ℝ} {e β A : ℝ}

/-- Outward march starting within one step of a maximum. -/
structure March (N S : ℕ) (e β A : ℝ) (x r : ℕ → ℝ) : Prop where
  pos : ∀ i, i ≤ N → 0 < x i
  falls : ∀ i, 0 < i → i < N → x (i + 1) ≤ x i
  step : ∀ i, i < N → Lower e (x i) (x (i + 1)) (r i)
  seed : β * A = x 0
  small : A ≤ S
  first : 0 < N → r 0 * A ≤ S
  scale : 0 < β
  nn : 0 ≤ e

namespace March

variable (h : March N S e β A x r)

include h

theorem pos_seed : 0 < A := pos_of_mul_pos_right (h.seed.symm ▸ h.pos 0 (by omega)) h.scale.le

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

theorem deficit (hk : k ≤ N) :
    x k - β * carry A r k ≤ 2 * k * e * x k + k * β := by
  induction k with
  | zero => simp [carry, h.seed]
  | succ k ih => exact h.move hk (ih (by omega))

/-- Output an integer at every step, including the seed. -/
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

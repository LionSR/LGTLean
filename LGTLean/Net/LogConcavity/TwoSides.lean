/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Outward

/-!
# Error in both integer passes

The scale is used only to certify accuracy, so the algorithm
never evaluates a reference coefficient.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

namespace Rates

/-- Conversion factor from one unit of the output to the target scale. -/
def unit (R : Rates) (N j S : ℕ) (x : ℕ → ℝ) := R.divisor N j * x j / S

namespace Valid

variable {N j S : ℕ} {e : ℝ} {x : ℕ → ℝ} {R : Rates} (h : R.Valid N j e x)

include h

theorem unit_pos (hS : 0 < S) : 0 < R.unit N j S x :=
  div_pos (mul_pos (divisor_pos _ _ _) (h.pos _ h.center)) (by positivity)

private theorem point (i : ℕ) (hi : i ≤ N) :
    x i ≤ ∑ l : Fin (N + 1), x l.val :=
  single_le_sum (f := fun l : Fin (N + 1) ↦ x l.val)
    (fun l _ ↦ (h.pos _ (by omega)).le) (mem_univ ⟨i, by omega⟩)

private theorem first (b : Bool) :
    R.initial N j b * x j ≤ ∑ l : Fin (N + 1), x l.val := by
  by_cases hb : 0 < length N j b
  · have hl := h.move hb
    rw [show site j b 0 = j by cases b <;> simp [site]] at hl
    rw [initial, ite_eq_left hb]
    exact hl.upper.trans (h.point _ (h.site_le hb))
  rw [initial, ite_eq_right hb, zero_mul]
  exact sum_nonneg fun i _ ↦ (h.pos _ (by omega)).le

theorem unit_bound (hS : 0 < S) :
    R.unit N j S x * S ≤ ∑ l : Fin (N + 1), x l.val := by
  rw [unit, div_mul_cancel₀ _ (by positivity), divisor, max_mul_of_nonneg _ _ (h.pos _ h.center).le,
    max_mul_of_nonneg _ _ (h.pos _ h.center).le, one_mul]
  exact max_le (h.point _ h.center) (max_le (h.first false) (h.first true))

theorem march (b : Bool) (hS : 0 < S) :
    March (length N j b) S e (R.unit N j S x) (S / R.divisor N j)
      (fun k ↦ x (site j b k)) (R.next j b) where
  pos k hk := h.pos _ (h.site_le hk)
  falls k := h.falls
  step k := h.move
  seed := by
    have hp := divisor_pos R N j
    rw [unit, show site j b 0 = j by cases b <;> simp [site]]
    field_simp
  small := div_le_self (by positivity) (divisor_ge _ _ _)
  first hb := by
    rw [← mul_div_assoc, div_le_iff₀ (divisor_pos _ _ _), mul_comm]
    exact mul_le_mul_of_nonneg_left (next_le _ _ _ _ hb) (by positivity)
  scale := h.unit_pos hS
  nn := h.nn

theorem digits_spec (hS : 0 < S) {K : ℕ} {i : Fin (N + 1)} (hi : i ∈ window N j K) :
    R.digits N j S i ≤ S ∧ R.unit N j S x * R.digits N j S i ≤ x i ∧
    x i - R.unit N j S x * R.digits N j S i ≤
      2 * K * e * x i + (K + 1) * R.unit N j S x := by
  let b := decide (i.val < j)
  let k := if b then j - i.val else i.val - j
  have hc := h.center
  have hw := mem_window.mp hi
  have hs : k ≤ length N j b ∧ k ≤ K ∧ site j b k = i.val := by
    simp only [k, b, length, site, decide_eq_true_eq]
    split <;> omega
  obtain ⟨hd, hu, hl⟩ := (h.march b hS).rounded hs.1
  rw [hs.2.2] at hu hl
  refine ⟨hd, hu, hl.trans ?_⟩
  have hp := h.pos i.val (by omega)
  have he := h.nn
  have ht := h.unit_pos hS
  gcongr <;> exact hs.2.1

end Valid

end Rates

end ManyBody.LogConcavity

end

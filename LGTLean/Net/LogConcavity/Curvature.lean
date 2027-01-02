/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pointwise bounds for strongly log-concave sequences

Use the ratio of successive terms. A curvature bound propagates
a one-sided test at a mode to a Gaussian bound at any distance.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- Second difference of the logarithm at most `-2c`.
Only indices from zero to N are used. -/
structure Curvature (N : ℕ) (c : ℝ) (w : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ c
  pos : ∀ i, i ≤ N → 0 < w i
  ratio : ∀ i, i + 2 ≤ N → Real.exp (2 * c) * (w i * w (i + 2)) ≤ w (i + 1) ^ 2

/-- The maximum need not be unique. -/
structure Mode (N : ℕ) (w : ℕ → ℝ) (m : ℕ) : Prop where
  le : m ≤ N
  max : ∀ i, i ≤ N → w i ≤ w m

variable {N m k : ℕ} {c : ℝ} {w : ℕ → ℝ}

theorem exists_mode (N : ℕ) (w : ℕ → ℝ) : ∃ m, Mode N w m := by
  obtain ⟨m, h, h'⟩ := (range (N + 1)).exists_max_image w (nonempty_range_iff.mpr (by omega))
  exact ⟨m, Nat.le_of_lt_succ (mem_range.mp h), fun i hi ↦ h' i (mem_range.mpr (by omega))⟩

theorem Mode.reflect (h : Mode N w m) : Mode N (fun i ↦ w (N - i)) (N - m) := by
  refine ⟨Nat.sub_le _ _, fun i _ ↦ ?_⟩
  rw [Nat.sub_sub_self h.le]
  exact h.max _ (Nat.sub_le _ _)

namespace Curvature

variable (h : Curvature N c w)

include h

theorem reflect : Curvature N c (fun i ↦ w (N - i)) where
  nonneg := h.nonneg
  pos _ _ := h.pos _ (Nat.sub_le _ _)
  ratio i hi := by
    have hh := h.ratio (N - (i + 2)) (by omega)
    rw [show N - (i + 2) + 2 = N - i by omega,
      show N - (i + 2) + 1 = N - (i + 1) by omega, mul_comm (w _)] at hh
    exact hh

/-- A one-sided bound at the reference point suffices. -/
theorem step (hs : m + 1 ≤ N → w (m + 1) ≤ w m) (hk : m + k + 1 ≤ N) :
    w (m + k + 1) ≤ Real.exp (-2 * c * k) * w (m + k) := by
  induction k with
  | zero => simpa using hs hk
  | succ k ih =>
    have ha := h.ratio (m + k) (by omega)
    have hb := h.pos (m + k) (by omega)
    have hc := h.pos (m + k + 1) (by omega)
    have he : Real.exp (2 * c) * Real.exp (-2 * c * ((k + 1 : ℕ) : ℝ)) =
        Real.exp (-2 * c * k) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [← Nat.add_assoc]
    apply le_of_mul_le_mul_left _ (mul_pos (Real.exp_pos (2 * c)) hb)
    calc
      _ = Real.exp (2 * c) * (w (m + k) * w (m + k + 2)) := by rw [mul_assoc]
      _ ≤ w (m + k + 1) ^ 2 := ha
      _ ≤ Real.exp (-2 * c * k) * w (m + k) * w (m + k + 1) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) hc.le
      _ = _ := by rw [← he]; ring

/-- A shift by k on the strict right tail gains k(k+1) in the exponent. -/
theorem shift (hm : Mode N w m) {j : ℕ} (hj : m < j) (hk : j + k ≤ N) :
    w (j + k) ≤ Real.exp (-c * k * (k + 1)) * w j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := h.step (m := m) (k := j + k - m) (fun h ↦ hm.max _ h) (by omega)
    rw [Nat.add_sub_of_le (show m ≤ j + k by omega)] at hs
    have hle : (↑(k + 1 : ℕ) : ℝ) ≤ ↑(j + k - m) :=
      by exact_mod_cast (by omega : k + 1 ≤ j + k - m)
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0) h.nonneg))
    calc
      _ ≤ Real.exp (-2 * c * ↑(j + k - m)) * w (j + k) := hs
      _ ≤ Real.exp (-2 * c * ↑(k + 1 : ℕ)) * (Real.exp (-c * k * (k + 1)) * w j) :=
        mul_le_mul he (ih (by omega)) (h.pos _ (by omega)).le (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

end Curvature

end ManyBody.LogConcavity

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gaussian decay of strongly log-concave sequences

A positive sequence `w 0, …, w N` is called here log-concave with curvature `c ≥ 0` if

  `exp (2c) * w i * w (i+2) ≤ w (i+1)²`   for `i + 2 ≤ N`,

that is, if the second difference of `log w` is at most `-2c` (`Curvature N c w`). A mode of `w` is
an index `m ≤ N` at which `w` is maximal (`Mode N w m`); it need not be unique.

The ratios `w (i+1) / w i` decrease at least by the factor `exp (-2c)` at each step. Hence, if
`w (m+1) ≤ w m`, the ratio at distance `k` to the right of `m` is at most `exp (-2ck)`, and for a
mode `m` and every `j > m`

  `w (j+k) ≤ exp (-c k (k+1)) * w j`.

The corresponding bounds to the left of `m` follow by reversing the sequence.

## Main definitions

* `ManyBody.LogConcavity.Curvature`, `ManyBody.LogConcavity.Mode`.

## Main results

* `ManyBody.LogConcavity.Curvature.step`: the bound on one ratio.
* `ManyBody.LogConcavity.Curvature.shift`: the Gaussian bound.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- The sequence `w` is positive on `0, …, N`, and the second difference of `log w` is at most
`-2c` there, where `c ≥ 0`. -/
structure Curvature (N : ℕ) (c : ℝ) (w : ℕ → ℝ) : Prop where
  /-- The number `c` is nonnegative. -/
  nonneg : 0 ≤ c
  /-- The sequence is positive. -/
  pos : ∀ i, i ≤ N → 0 < w i
  /-- The bound on the second difference of the logarithm. -/
  ratio : ∀ i, i + 2 ≤ N → Real.exp (2 * c) * (w i * w (i + 2)) ≤ w (i + 1) ^ 2

/-- The sequence `w` on `0, …, N` is maximal at `m`. The maximum need not be unique. -/
structure Mode (N : ℕ) (w : ℕ → ℝ) (m : ℕ) : Prop where
  /-- The index lies in the interval. -/
  le : m ≤ N
  /-- The value at `m` is the largest one. -/
  max : ∀ i, i ≤ N → w i ≤ w m

variable {N m k : ℕ} {c : ℝ} {w : ℕ → ℝ}

/-- Every sequence on `0, …, N` has a mode. -/
theorem exists_mode (N : ℕ) (w : ℕ → ℝ) : ∃ m, Mode N w m := by
  obtain ⟨m, h, h'⟩ := (range (N + 1)).exists_max_image w (nonempty_range_iff.mpr (by omega))
  exact ⟨m, Nat.le_of_lt_succ (mem_range.mp h), fun i hi ↦ h' i (mem_range.mpr (by omega))⟩

/-- Reversing the sequence maps the mode `m` to `N - m`. -/
theorem Mode.reflect (h : Mode N w m) : Mode N (fun i ↦ w (N - i)) (N - m) := by
  refine ⟨Nat.sub_le _ _, fun i _ ↦ ?_⟩
  rw [Nat.sub_sub_self h.le]
  exact h.max _ (Nat.sub_le _ _)

namespace Curvature

variable (h : Curvature N c w)

include h

/-- The curvature bound is preserved when the sequence is reversed. -/
theorem reflect : Curvature N c (fun i ↦ w (N - i)) where
  nonneg := h.nonneg
  pos _ _ := h.pos _ (Nat.sub_le _ _)
  ratio i hi := by
    have hh := h.ratio (N - (i + 2)) (by omega)
    rw [show N - (i + 2) + 2 = N - i by omega,
      show N - (i + 2) + 1 = N - (i + 1) by omega, mul_comm (w _)] at hh
    exact hh

/-- If `w (m+1) ≤ w m`, then `w (m+k+1) ≤ exp (-2ck) * w (m+k)`. -/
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

/-- To the right of a mode `m`, `w (j+k) ≤ exp (-c k (k+1)) * w j` for `j > m`. -/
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

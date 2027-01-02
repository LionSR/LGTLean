/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Curvature

/-!
# Symmetric sequences broader than a cubed binomial

Use two monotone ratios. The ordinary ratio gives a peak at
the center. Dividing out the cubed binomial makes the ratio
increasing and gives a converse bound on concentration.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- A symmetric log-concave profile whose quotient by
`(N.choose i)^3` is log-convex. -/
structure Profile (N : ℕ) (x : ℕ → ℝ) : Prop where
  pos : ∀ i, i ≤ N → 0 < x i
  symm : ∀ i, i ≤ N → x (N - i) = x i
  lc : ∀ i, i + 2 ≤ N → x i * x (i + 2) ≤ x (i + 1) ^ 2
  grow : ∀ i, i + 2 ≤ N →
    ((i + 1 : ℕ) : ℝ) ^ 3 * x (i + 1) / (((N - i : ℕ) : ℝ) ^ 3 * x i) ≤
    ((i + 2 : ℕ) : ℝ) ^ 3 * x (i + 2) / (((N - (i + 1) : ℕ) : ℝ) ^ 3 * x (i + 1))

namespace Profile

variable {N i j : ℕ} {x : ℕ → ℝ} (h : Profile N x)

include h

theorem ratio (hij : i ≤ j) (hj : j < N) : x (j + 1) / x j ≤ x (i + 1) / x i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine le_trans ?_ (ih (by omega))
    rw [div_le_div_iff₀ (h.pos _ (by omega)) (h.pos _ (by omega)), mul_comm (x (j + 1 + 1)), ← sq]
    exact h.lc _ (by omega)

theorem adjusted (hij : i ≤ j) (hj : j < N) :
    ((i + 1 : ℕ) : ℝ) ^ 3 * x (i + 1) / (((N - i : ℕ) : ℝ) ^ 3 * x i) ≤
    ((j + 1 : ℕ) : ℝ) ^ 3 * x (j + 1) / (((N - j : ℕ) : ℝ) ^ 3 * x j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.grow _ hj)

omit h in
private theorem square_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a / b ≤ b / a) :
    a ≤ b := by
  rw [div_le_div_iff₀ hb ha, ← sq, ← sq] at h
  exact (sq_le_sq₀ ha.le hb.le).mp h

theorem descending (hi : N / 2 ≤ i) (hi' : i < N) : x (i + 1) ≤ x i := by
  have hr := h.ratio (i := N - (i + 1)) (j := i) (by omega) hi'
  rw [h.symm _ hi', show N - (i + 1) + 1 = N - i by omega, h.symm _ hi'.le] at hr
  exact square_root (h.pos _ hi') (h.pos _ hi'.le) hr

theorem broad (hi : N / 2 ≤ i) (hi' : i < N) :
    ((N - i : ℕ) : ℝ) ^ 3 * x i ≤ ((i + 1 : ℕ) : ℝ) ^ 3 * x (i + 1) := by
  have hr := h.adjusted (i := N - (i + 1)) (j := i) (by omega) hi'
  rw [Nat.sub_sub_self (show i + 1 ≤ N by omega), show N - (i + 1) + 1 = N - i by omega,
    h.symm i hi'.le, h.symm (i + 1) hi'] at hr
  have := Nat.sub_pos_of_lt hi'
  have := h.pos i hi'.le
  have := h.pos (i + 1) hi'
  exact square_root (by positivity) (by positivity) hr

theorem right (hi : N / 2 ≤ i) (hij : i ≤ j) (hj : j ≤ N) : x j ≤ x i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (h.descending (by omega) hj).trans (ih (by omega))

theorem peak : Mode N x (N / 2) := by
  refine ⟨by omega, fun i hi ↦ ?_⟩
  by_cases hl : N / 2 ≤ i
  · exact h.right le_rfl hl hi
  · rw [← h.symm i hi]
    exact h.right le_rfl (by omega) (by omega)

theorem prev (hi : i < N) :
    ((i + 1 : ℕ) : ℝ) ^ 3 * x (i + 1) ≤ (N : ℝ) ^ 3 * x i := by
  by_cases hl : N / 2 ≤ i
  · exact mul_le_mul (by gcongr; omega) (h.descending hl hi) (h.pos _ hi).le (by positivity)
  have hh := h.broad (i := N - (i + 1)) (by omega) (by omega)
  rw [Nat.sub_sub_self (show i + 1 ≤ N by omega), show N - (i + 1) + 1 = N - i by omega,
    h.symm i hi.le, h.symm (i + 1) hi] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by gcongr; omega) (h.pos _ hi.le).le)

theorem next (hi : i < N) :
    ((N - i : ℕ) : ℝ) ^ 3 * x i ≤ (N : ℝ) ^ 3 * x (i + 1) := by
  have hh := h.prev (i := N - (i + 1)) (by omega)
  rwa [show N - (i + 1) + 1 = N - i by omega, h.symm i hi.le, h.symm (i + 1) hi] at hh

end Profile

end ManyBody.LogConcavity

end

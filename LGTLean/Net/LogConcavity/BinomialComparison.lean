/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Curvature

/-!
# Symmetric sequences between log-concave and a cubed binomial distribution

Consider positive sequences `x 0, …, x N` that are symmetric, `x (N - i) = x i`, log-concave, and
such that `x i / (N.choose i)³` is log-convex. These conditions are the structure `Profile N x`.
They state that the ratio `x (i+1) / x i` decreases and that the ratio

  `(i+1)³ x (i+1) / ((N-i)³ x i)`

increases. By symmetry the first ratio is at most one to the right of the centre, so that `x` is
maximal at `N / 2`; and the second is at least one there, so that `x` decays at most as fast as the
cubed binomial coefficients:

  `(N-i)³ x i ≤ (i+1)³ x (i+1)`   for `N / 2 ≤ i < N`.

## Main definitions

* `ManyBody.LogConcavity.Profile`.

## Main results

* `ManyBody.LogConcavity.Profile.peak`: the maximum at the centre.
* `ManyBody.LogConcavity.Profile.broad`: the lower bound on the ratios.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- A positive, symmetric and log-concave sequence on `0, …, N` whose quotient by `(N.choose i)³`
is log-convex. -/
structure Profile (N : ℕ) (x : ℕ → ℝ) : Prop where
  /-- The sequence is positive. -/
  pos : ∀ i, i ≤ N → 0 < x i
  /-- The sequence is symmetric. -/
  symm : ∀ i, i ≤ N → x (N - i) = x i
  /-- The sequence is log-concave. -/
  lc : ∀ i, i + 2 ≤ N → x i * x (i + 2) ≤ x (i + 1) ^ 2
  /-- The consecutive ratios of `x i / (N.choose i)³` increase. -/
  grow : ∀ i, i + 2 ≤ N →
    ((i + 1 : ℕ) : ℝ) ^ 3 * x (i + 1) / (((N - i : ℕ) : ℝ) ^ 3 * x i) ≤
    ((i + 2 : ℕ) : ℝ) ^ 3 * x (i + 2) / (((N - (i + 1) : ℕ) : ℝ) ^ 3 * x (i + 1))

namespace Profile

variable {N i j : ℕ} {x : ℕ → ℝ} (h : Profile N x)

include h

/-- The ratios `x (i+1) / x i` decrease. -/
theorem ratio (hij : i ≤ j) (hj : j < N) : x (j + 1) / x j ≤ x (i + 1) / x i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine le_trans ?_ (ih (by omega))
    rw [div_le_div_iff₀ (h.pos _ (by omega)) (h.pos _ (by omega)), mul_comm (x (j + 1 + 1)), ← sq]
    exact h.lc _ (by omega)

/-- The ratios `(i+1)³ x (i+1) / ((N-i)³ x i)` increase. -/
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

/-- The sequence decreases from `N / 2` on. -/
theorem descending (hi : N / 2 ≤ i) (hi' : i < N) : x (i + 1) ≤ x i := by
  have hr := h.ratio (i := N - (i + 1)) (j := i) (by omega) hi'
  rw [h.symm _ hi', show N - (i + 1) + 1 = N - i by omega, h.symm _ hi'.le] at hr
  exact square_root (h.pos _ hi') (h.pos _ hi'.le) hr

/-- For `N / 2 ≤ i < N`, `(N-i)³ x i ≤ (i+1)³ x (i+1)`: to the right of the centre the sequence
decays at most as fast as the cubed binomial coefficients. -/
theorem broad (hi : N / 2 ≤ i) (hi' : i < N) :
    ((N - i : ℕ) : ℝ) ^ 3 * x i ≤ ((i + 1 : ℕ) : ℝ) ^ 3 * x (i + 1) := by
  have hr := h.adjusted (i := N - (i + 1)) (j := i) (by omega) hi'
  rw [Nat.sub_sub_self (show i + 1 ≤ N by omega), show N - (i + 1) + 1 = N - i by omega,
    h.symm i hi'.le, h.symm (i + 1) hi'] at hr
  have := Nat.sub_pos_of_lt hi'
  have := h.pos i hi'.le
  have := h.pos (i + 1) hi'
  exact square_root (by positivity) (by positivity) hr

/-- To the right of the centre the sequence decreases. -/
theorem right (hi : N / 2 ≤ i) (hij : i ≤ j) (hj : j ≤ N) : x j ≤ x i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (h.descending (by omega) hj).trans (ih (by omega))

/-- The sequence is maximal at `N / 2`. -/
theorem peak : Mode N x (N / 2) := by
  refine ⟨by omega, fun i hi ↦ ?_⟩
  by_cases hl : N / 2 ≤ i
  · exact h.right le_rfl hl hi
  · rw [← h.symm i hi]
    exact h.right le_rfl (by omega) (by omega)

/-- For all `i < N`, `(i+1)³ x (i+1) ≤ N³ x i`. -/
theorem prev (hi : i < N) :
    ((i + 1 : ℕ) : ℝ) ^ 3 * x (i + 1) ≤ (N : ℝ) ^ 3 * x i := by
  by_cases hl : N / 2 ≤ i
  · exact mul_le_mul (by gcongr; omega) (h.descending hl hi) (h.pos _ hi).le (by positivity)
  have hh := h.broad (i := N - (i + 1)) (by omega) (by omega)
  rw [Nat.sub_sub_self (show i + 1 ≤ N by omega), show N - (i + 1) + 1 = N - i by omega,
    h.symm i hi.le, h.symm (i + 1) hi] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by gcongr; omega) (h.pos _ hi.le).le)

/-- For all `i < N`, `(N-i)³ x i ≤ N³ x (i+1)`. -/
theorem next (hi : i < N) :
    ((N - i : ℕ) : ℝ) ^ 3 * x i ≤ (N : ℝ) ^ 3 * x (i + 1) := by
  have hh := h.prev (i := N - (i + 1)) (by omega)
  rwa [show N - (i + 1) + 1 = N - i by omega, h.symm i hi.le, h.symm (i + 1) hi] at hh

end Profile

end ManyBody.LogConcavity

end

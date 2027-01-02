/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.BinomialComparison

/-!
# A Gaussian lower bound near the centre

Let `x 0, …, x N` be positive, symmetric and log-concave with `x i / (N.choose i)³` log-convex
(`Profile N x`). Then `x` is maximal at `N / 2`, and for `4 s ≤ N`

  `x i ≥ exp (-12 s² / N) * x (N / 2)`   for `N / 2 - s < i ≤ N / 2 + s`.

To the right of the centre `x (i+1) / x i` is at least the corresponding ratio of cubed binomial
coefficients, which at distance `j < s` is at least `exp (-12 (2j+1) / N)`; the product of these
bounds gives the exponent `12 s² / N`. The left side follows by symmetry.

## Main results

* `ManyBody.LogConcavity.Profile.envelope`: the bound at distance `s` to the right.
* `ManyBody.LogConcavity.Profile.central`: the bound on the `2s` central indices.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

namespace Profile

variable {N i s j : ℕ} {x : ℕ → ℝ}

private theorem factor (hs : 4 * (j + 1) ≤ N) :
    ((N / 2 + j + 1 : ℕ) : ℝ) ≤
      Real.exp (4 * (2 * j + 1) / N) * (N - (N / 2 + j) : ℕ) := by
  let u := N - (N / 2 + j)
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hu : (N : ℝ) ≤ 4 * u := by exact_mod_cast (show N ≤ 4 * u by dsimp [u]; omega)
  have hh : ((N / 2 + j + 1 : ℕ) : ℝ) ≤ 2 * j + 1 + u := by
    exact_mod_cast (show N / 2 + j + 1 ≤ 2 * j + 1 + u by dsimp [u]; omega)
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (4 * (2 * j + 1) / N)) (Nat.cast_nonneg u)))
  rw [add_mul, one_mul, div_mul_eq_mul_div, add_le_add_iff_right]
  rw [le_div_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 * j + 1 by positivity)]

variable (h : Profile N x)

include h

private theorem increase (hs : 4 * (j + 1) ≤ N) :
    x (N / 2 + j) ≤ Real.exp (12 * (2 * j + 1) / N) * x (N / 2 + j + 1) := by
  let i := N / 2 + j
  have hi : i < N := by dsimp [i]; omega
  have hp : 0 < N - i := by omega
  refine le_of_mul_le_mul_left ((h.broad (by dsimp [i]; omega) hi).trans ?_)
    (pow_pos (Nat.cast_pos.mpr hp) 3)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (factor hs) 3) (h.pos _ hi).le).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul,
    show (↑(3 : ℕ) : ℝ) * (4 * (2 * j + 1) / N) = 12 * (2 * j + 1) / N by push_cast; ring]
  rw [mul_comm (Real.exp _), mul_assoc]

/-- For `4 s ≤ N`, `x (N/2) ≤ exp (12 s² / N) * x (N/2 + s)`. -/
theorem envelope (hs : 4 * s ≤ N) :
    x (N / 2) ≤ Real.exp (12 * (s : ℝ) ^ 2 / N) * x (N / 2 + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    refine (ih (by omega)).trans ((mul_le_mul_of_nonneg_left (h.increase hs)
      (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- For `4 s ≤ N`, the `2s` values with `N/2 - s < i ≤ N/2 + s` are at least `exp (-12 s² / N)`
times the largest value. -/
theorem central (hs : 4 * s ≤ N) (hl : N / 2 - s < i) (hr : i ≤ N / 2 + s) :
    Real.exp (-(12 * (s : ℝ) ^ 2 / N)) * x (N / 2) ≤ x i := by
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  apply (h.envelope hs).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  by_cases hi : N / 2 ≤ i
  · exact h.right hi hr (by omega)
  · rw [← h.symm i (by omega)]
    exact h.right (by omega) (by omega) (by omega)

end Profile

end ManyBody.LogConcavity

end

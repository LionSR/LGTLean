/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.RelativeRatios

/-!
# Lower bounds for ratios with a controlled relative error

Let `a, b > 0`. The relation `Lower e a b r` says that `r ≥ 0` is a lower bound of the ratio
`b / a` with relative error at most `2e`, that is, `0 ≤ b - r a ≤ 2 e b`. Such a bound is obtained
from two positive numbers `u`, `v` whose ratio agrees with `b / a` up to a factor in
`[exp (-e), exp e]`: for `e ≤ 1`, take `r = (1 - e) v / u`.

In particular, if the consecutive ratios of two sequences `x`, `y` agree in this sense at `i`
(`Edge e x y i`), then `(1 - e) y (i+1) / y i` and `(1 - e) y i / y (i+1)` are lower bounds of the
ratios of `x` in the two directions.

## Main results

* `ManyBody.LogConcavity.discounted`, `ManyBody.LogConcavity.Edge.forward`,
  `ManyBody.LogConcavity.Edge.backward`.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- The number `r ≥ 0` is a lower bound of `b / a` with relative error at most `2e`: `r a ≤ b` and
`b - r a ≤ 2 e b`. -/
structure Lower (e a b r : ℝ) : Prop where
  /-- The number `r` is nonnegative. -/
  nn : 0 ≤ r
  /-- The product `r a` does not exceed `b`. -/
  upper : r * a ≤ b
  /-- The product `r a` falls short of `b` by at most `2 e b`. -/
  lower : b - r * a ≤ 2 * e * b

variable {e a b u v r : ℝ}

/-- A lower bound of `b / a` is at most one if `b ≤ a` and `a > 0`. -/
theorem Lower.le_one (h : Lower e a b r) (ha : 0 < a) (hb : b ≤ a) : r ≤ 1 := by
  exact le_of_mul_le_mul_right ((h.upper.trans hb).trans_eq (one_mul _).symm) ha

/-- If `v / u` and `b / a` agree up to a factor between `exp (-e)` and `exp e`, and `e ≤ 1`, then
`(1 - e) v / u` is a lower bound of `b / a` with relative error at most `2e`. -/
theorem discounted (he : e ≤ 1) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hh : v * a ≤ Real.exp e * (b * u)) (hl : b * u ≤ Real.exp e * (v * a)) :
    Lower e a b ((1 - e) * v / u) := by
  have hp := sub_nonneg.mpr he
  have hf : (1 - e) * Real.exp e ≤ 1 := by
    have hh' := Real.add_one_le_exp (-e)
    rw [Real.exp_neg, ← sub_eq_neg_add] at hh'
    rw [← one_div] at hh'
    exact (le_div_iff₀ (Real.exp_pos _)).mp hh'
  have hs {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ Real.exp e * y) : (1 - e) * x ≤ y := by
    apply (mul_le_mul_of_nonneg_left h hp).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hy hf
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hu, mul_assoc]
    exact hs (by positivity) hh
  · have h₁ := hs (by positivity) hl
    have h₂ := mul_le_mul_of_nonneg_left h₁ hp
    rw [div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ hu]
    linarith only [h₂, mul_nonneg (sq_nonneg e) (mul_pos hb hu).le]

variable {x y : ℕ → ℝ} {i : ℕ}

/-- If the ratios of `x` and `y` at `i` agree up to `exp (±e)`, then `(1 - e) y (i+1) / y i` is a
lower bound of `x (i+1) / x i` with relative error at most `2e`. -/
theorem Edge.forward (h : Edge e x y i) (he : e ≤ 1)
    (hl : 0 < x i) (hr : 0 < x (i + 1)) :
    Lower e (x i) (x (i + 1)) ((1 - e) * y (i + 1) / y i) :=
  discounted he hl hr h.left h.right h.upper h.lower

/-- If the ratios of `x` and `y` at `i` agree up to `exp (±e)`, then `(1 - e) y i / y (i+1)` is a
lower bound of `x i / x (i+1)` with relative error at most `2e`. -/
theorem Edge.backward (h : Edge e x y i) (he : e ≤ 1)
    (hl : 0 < x i) (hr : 0 < x (i + 1)) :
    Lower e (x (i + 1)) (x i) ((1 - e) * y i / y (i + 1)) := by
  apply discounted he hr hl h.right h.left
  · rw [mul_comm (y i), mul_comm (x i)]; exact h.lower
  · rw [mul_comm (y i), mul_comm (x i)]; exact h.upper

end ManyBody.LogConcavity

end

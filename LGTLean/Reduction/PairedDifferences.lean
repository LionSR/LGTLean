/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An inequality for the squared differences of four numbers

Let `u, v, w, z ∈ ℂ`, `x = |u - w|² + |v - z|²` and `y = |u - z|² + |v - w|²`. If `k ≤ a`, `k ≤ b`
and `2t ≤ a + b`, then

    t (x + y) + (k - t) (|u - v|² + |w - z|²) ≤ a x + b y.

So one of the coefficients `a`, `b` may be negative if the differences within the pairs `{u, v}` and
`{w, z}` are also controlled. The proof uses `|x - y| ≤ |u - v|² + |w - z|² ≤ x + y`.

## Main results

* `LGT.paired_differences_le`.
-/

noncomputable section

namespace LGT

private theorem weighted_pair_le {a b k x y d : ℝ} (ha : k ≤ a) (hb : k ≤ b)
    (hs : 0 ≤ a + b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : x - y ≤ d) (hr : y - x ≤ d) (hu : d ≤ x + y) :
    k * d ≤ a * x + b * y := by
  rcases le_total 0 k with hk | hk
  · linarith [mul_le_mul_of_nonneg_left hu hk, mul_le_mul_of_nonneg_right ha hx,
      mul_le_mul_of_nonneg_right hb hy]
  rcases le_total y x with h | h
  · linarith [mul_le_mul_of_nonpos_left hl hk, mul_le_mul_of_nonneg_right ha (sub_nonneg.2 h),
      mul_nonneg hs hy]
  · linarith [mul_le_mul_of_nonpos_left hr hk, mul_le_mul_of_nonneg_right hb (sub_nonneg.2 h),
      mul_nonneg hs hx]

/-- For `k ≤ a`, `k ≤ b` and `2t ≤ a + b`, the sum `a x + b y` of the squared differences between
the pairs `{u, v}` and `{w, z}`, with `x = |u - w|² + |v - z|²` and `y = |u - z|² + |v - w|²`, is at
least `t (x + y) + (k - t) (|u - v|² + |w - z|²)`. -/
theorem paired_differences_le {a b k t : ℝ} (ha : k ≤ a) (hb : k ≤ b)
    (hs : 2 * t ≤ a + b) (u v w z : ℂ) :
    let x := ‖u - w‖ ^ 2 + ‖v - z‖ ^ 2
    let y := ‖u - z‖ ^ 2 + ‖v - w‖ ^ 2
    t * (x + y) + (k - t) * (‖u - v‖ ^ 2 + ‖w - z‖ ^ 2) ≤ a * x + b * y := by
  intro x y
  have h₁ : x - y ≤ ‖u - v‖ ^ 2 + ‖w - z‖ ^ 2 := by
    have h := sq_nonneg ‖(u - v) + (w - z)‖
    simp only [x, y, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at h ⊢
    linarith
  have h₂ : y - x ≤ ‖u - v‖ ^ 2 + ‖w - z‖ ^ 2 := by
    have h := sq_nonneg ‖(u - v) - (w - z)‖
    simp only [x, y, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h ⊢
    linarith
  have h₃ : ‖u - v‖ ^ 2 + ‖w - z‖ ^ 2 ≤ x + y := by
    have h := sq_nonneg ‖(u + v) - (w + z)‖
    simp only [x, y, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at h ⊢
    linarith
  have hx : 0 ≤ x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy : 0 ≤ y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [weighted_pair_le (show k - t ≤ a - t by linarith)
    (show k - t ≤ b - t by linarith) (by linarith : 0 ≤ a - t + (b - t)) hx hy h₁ h₂ h₃]

end LGT

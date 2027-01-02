/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Curvature

/-!
# Comparing the consecutive ratios of two sequences

Let `x` and `y` be positive sequences. The relation `Edge c x y i` says that the ratios of their
values at `i + 1` and `i` agree up to a factor in `[exp (-c), exp c]`. It does not change if `x` or
`y` is multiplied by a positive constant. Equivalently, `log y - log x` changes by at most `c` from
`i` to `i + 1`. Adding these changes over an interval shows that `log y - log x` changes by at most
`(b - a) c` from `a` to `b`.

## Main definitions

* `ManyBody.LogConcavity.Edge`.

## Main results

* `ManyBody.LogConcavity.Edge.log`, `ManyBody.LogConcavity.Edge.accumulate`.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

/-- The ratios `y (i+1) / y i` and `x (i+1) / x i` agree up to a factor between `exp (-c)` and
`exp c`. The conditions are written without division; positivity is required only for `y`. -/
structure Edge (c : ℝ) (x y : ℕ → ℝ) (i : ℕ) : Prop where
  /-- The value `y i` is positive. -/
  left : 0 < y i
  /-- The value `y (i+1)` is positive. -/
  right : 0 < y (i + 1)
  /-- The ratio of `y` is at most `exp c` times that of `x`. -/
  upper : y (i + 1) * x i ≤ Real.exp c * (x (i + 1) * y i)
  /-- The ratio of `x` is at most `exp c` times that of `y`. -/
  lower : x (i + 1) * y i ≤ Real.exp c * (y (i + 1) * x i)

variable {x y : ℕ → ℝ} {c : ℝ} {i m : ℕ}

/-- If `x` is positive at `i` and `i + 1`, then `log y - log x` changes by at most `c` between
these indices. -/
theorem Edge.log (h : Edge c x y i) (hx : 0 < x i) (hx' : 0 < x (i + 1)) :
    |(Real.log (y (i + 1)) - Real.log (x (i + 1))) -
      (Real.log (y i) - Real.log (x i))| ≤ c := by
  have hl := Real.log_le_log (mul_pos h.right hx) h.upper
  have hr := Real.log_le_log (mul_pos hx' h.left) h.lower
  simp only [Real.log_mul h.right.ne' hx.ne', Real.log_mul hx'.ne' h.left.ne',
    Real.log_mul (Real.exp_pos _).ne' (mul_pos hx' h.left).ne',
    Real.log_mul (Real.exp_pos _).ne' (mul_pos h.right hx).ne', Real.log_exp] at hl hr
  exact abs_le.mpr ⟨by linarith only [hr], by linarith only [hl]⟩

/-- If the ratios agree up to `exp (±c)` at every step from `a` to `b`, and `x` is positive there,
then `log y - log x` changes by at most `(b - a) c` from `a` to `b`. -/
theorem Edge.accumulate {a b : ℕ} (hab : a ≤ b)
    (hx : ∀ i, a ≤ i → i ≤ b → 0 < x i)
    (h : ∀ i, a ≤ i → i < b → Edge c x y i) :
    |(Real.log (y b) - Real.log (x b)) - (Real.log (y a) - Real.log (x a))| ≤
      (b - a : ℕ) * c := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have ht := (h b hb (by omega)).log (hx _ hb (by omega)) (hx _ (by omega) le_rfl)
    have hs := ih (fun i hi _ ↦ hx i hi (by omega)) (fun i hi _ ↦ h i hi (by omega))
    rw [show b + 1 - a = b - a + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm _ c]
    exact (abs_sub_le _ _ _).trans (add_le_add ht hs)

end ManyBody.LogConcavity

end

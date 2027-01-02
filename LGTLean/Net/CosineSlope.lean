/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Functions that are nearly affine in the cosine

A function `f : ℝ → ℝ` has the cosine slope `a` up to `ε` (`LGT.HasCosineSlope f a ε`) if

`|f x - f y - a (cos y - cos x)| ≤ ε |cos x - cos y|` for all `x, y`.

So `f x` is `c - a cos x`, up to an error whose difference quotients in the variable `cos x` are at
most `ε`. An example is the energy of a particle on a lattice as a function of its momentum. Since
the error vanishes with `cos x - cos y`, the sign of `f x - f y` is determined for `ε < a`, also
near the stationary points `0` and `π` of the cosine.

## Main results

* `LGT.HasCosineSlope.eq`: `f x` only depends on `cos x`.
* `LGT.HasCosineSlope.strictMonoOn`: if `ε < a`, then `f` is strictly increasing on `[0, π]`.
* `LGT.HasCosineSlope.deriv_bound`: `|f' x - a sin x| ≤ ε |sin x|` where `f` is differentiable.
-/

open Filter

noncomputable section

namespace LGT

open scoped Topology

/-- `|f x - f y - a (cos y - cos x)| ≤ ε |cos x - cos y|` for all `x` and `y`: the difference
quotients of `f` with respect to `- cos x` lie in `[a - ε, a + ε]`. -/
def HasCosineSlope (f : ℝ → ℝ) (a ε : ℝ) : Prop :=
  ∀ x y, |f x - f y - a * (Real.cos y - Real.cos x)| ≤ ε * |Real.cos x - Real.cos y|

namespace HasCosineSlope

variable {f g : ℝ → ℝ} {a b ε δ : ℝ}

/-- The slopes of a difference are subtracted and the errors are added. -/
theorem sub (hf : HasCosineSlope f a ε) (hg : HasCosineSlope g b δ) :
    HasCosineSlope (fun t ↦ f t - g t) (a - b) (ε + δ) := by
  intro x y
  rw [add_mul]
  refine (le_trans ?_ (add_le_add (hf x y) (hg x y)))
  exact le_trans (le_of_eq (congrArg abs (by ring))) (abs_sub _ _)

/-- `f x = f y` if `cos x = cos y`. -/
theorem eq (hf : HasCosineSlope f a ε) {x y : ℝ} (hxy : Real.cos x = Real.cos y) :
    f x = f y := by
  have h := hf x y
  simpa [hxy, sub_eq_zero] using h

/-- If `ε < a` and `cos y < cos x`, then `f x < f y`. -/
theorem strict (hf : HasCosineSlope f a ε) (ha : ε < a) {x y : ℝ}
    (hxy : Real.cos y < Real.cos x) : f x < f y := by
  have h := hf x y
  rw [abs_of_pos (sub_pos.mpr hxy)] at h
  linarith [(abs_le.mp h).2, mul_pos (sub_pos.mpr ha) (sub_pos.mpr hxy)]

/-- If `ε < a`, then `f` is strictly increasing on `[0, π]`. -/
theorem strictMonoOn (hf : HasCosineSlope f a ε) (ha : ε < a) :
    StrictMonoOn f (Set.Icc 0 Real.pi) :=
  fun _ hx _ hy hxy ↦ hf.strict ha (Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy)

/-- **The derivative**: `|f' x - a sin x| ≤ ε |sin x|` at every point where `f` is differentiable.
The error vanishes at the multiples of `π`. -/
theorem deriv_bound (hf : HasCosineSlope f a ε) {x : ℝ} (h : DifferentiableAt ℝ f x) :
    |deriv f x - a * Real.sin x| ≤ ε * |Real.sin x| := by
  have h₁ := hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt
  have h₂ := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_cos x)
  rw [show deriv f x - a * Real.sin x = deriv f x + a * -Real.sin x by ring, ← abs_neg (Real.sin x)]
  refine le_of_tendsto_of_tendsto' (h₁.add (h₂.const_mul a)).abs (h₂.abs.const_mul ε) fun y ↦ ?_
  rw [slope_def_field, slope_def_field, ← mul_div_assoc, ← add_div, abs_div, abs_div,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact le_trans (le_of_eq (congrArg abs (by ring))) (hf y x)

end HasCosineSlope

end LGT

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Error bounds in a cosine coordinate

The estimate still detects the sign of the dispersion close to a
stationary point of cosine, where an absolute derivative error would
be inconclusive. This file belongs in QICLean.
-/

open Filter

noncomputable section

namespace LGT

open scoped Topology

/-- The slope in `1 - cos x` belongs to `[a-ε, a+ε]` for all secants. -/
def HasCosineSlope (f : ℝ → ℝ) (a ε : ℝ) : Prop :=
  ∀ x y, |f x - f y - a * (Real.cos y - Real.cos x)| ≤ ε * |Real.cos x - Real.cos y|

namespace HasCosineSlope

variable {f g : ℝ → ℝ} {a b ε δ : ℝ}

theorem sub (hf : HasCosineSlope f a ε) (hg : HasCosineSlope g b δ) :
    HasCosineSlope (fun t ↦ f t - g t) (a - b) (ε + δ) := by
  intro x y
  rw [add_mul]
  refine (le_trans ?_ (add_le_add (hf x y) (hg x y)))
  exact le_trans (le_of_eq (congrArg abs (by ring))) (abs_sub _ _)

theorem eq (hf : HasCosineSlope f a ε) {x y : ℝ} (hxy : Real.cos x = Real.cos y) :
    f x = f y := by
  have h := hf x y
  simpa [hxy, sub_eq_zero] using h

theorem strict (hf : HasCosineSlope f a ε) (ha : ε < a) {x y : ℝ}
    (hxy : Real.cos y < Real.cos x) : f x < f y := by
  have h := hf x y
  rw [abs_of_pos (sub_pos.mpr hxy)] at h
  linarith [(abs_le.mp h).2, mul_pos (sub_pos.mpr ha) (sub_pos.mpr hxy)]

theorem strictMonoOn (hf : HasCosineSlope f a ε) (ha : ε < a) :
    StrictMonoOn f (Set.Icc 0 Real.pi) :=
  fun _ hx _ hy hxy ↦ hf.strict ha (Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy)

/-- **Velocity with a vanishing error at both endpoints**. -/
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

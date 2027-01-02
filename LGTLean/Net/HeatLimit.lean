/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatKernel

/-!
# The Gaussian limit of the heat kernel of a dispersion relation

For a function `E` on `[-π, π]^D` let

`p_t(x) = (2π)^{-D} ∫ e^{-t (E(k) - E(0))} e^{i x·k} dk` (`LGT.bandHeatKernel`).

Assume that `E` is continuous, that `|E(k) - E(0) - b |k|²| ≤ b A |k|⁴`, and that
`E(k) - E(0) ≥ 2 c b |k|²` with `b > 0`, `0 < c ≤ 1/2` and `A ≥ 0`
(`LGT.HasHeatEstimate E b c 0 A`). Then there is a constant `K` such that for all `t > 0` and all
`x`

`|(4π b t)^{D/2} p_t(x) - e^{-|x|² / (4 b t)}| ≤ K / t`.

So `(4π b t)^{D/2} p_t(√t x)` tends to `e^{-|x|² / (4 b)}`, and at `x = 0` to `1`.

## Main definitions

* `LGT.HasGaussianLimit E b K`: the uniform estimate above.

## Main results

* `LGT.HasHeatEstimate.gaussian_limit`: the estimate holds with some `K`.
* `LGT.HasGaussianLimit.tendsto`, `LGT.HasGaussianLimit.origin`: the limits.
-/

open Finset Real Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ}

/-- For all `t > 0` and all positions `x`, `|(4π b t)^{D/2} p_t(x) - e^{-|x|² / (4 b t)}| ≤ K / t`,
with positive constants `b` and `K`. -/
structure HasGaussianLimit (E : (Fin D → ℝ) → ℝ) (b K : ℝ) : Prop where
  /-- The coefficient `b` of `|k|²` is positive. -/
  pos : 0 < b
  /-- The constant `K` is positive. -/
  constant_pos : 0 < K
  /-- The estimate, uniformly in the position `x`. -/
  error : ∀ t : ℝ, 0 < t → ∀ x,
    ‖(heatScale D (b * t) : ℂ) * bandHeatKernel E t x -
      (exp (-momentumSq x / (4 * (b * t))) : ℂ)‖ ≤ K / t

variable {E : (Fin D → ℝ) → ℝ} {b c A K : ℝ}

/-- If `E(k) - E(0)` is `b |k|²` up to `b A |k|⁴` and is bounded below by a positive multiple of
`|k|²`, then the heat kernel is a Gaussian up to an error of order `1 / t`. -/
theorem HasHeatEstimate.gaussian_limit (h : HasHeatEstimate E b c 0 A) :
    ∃ K, HasGaussianLimit E b K := by
  have hc := h.decay
  have hb := h.pos
  have hA := h.fourth
  refine ⟨(4 * A / c ^ 2 + 1 / c) / b / c ^ ((D : ℝ) / 2), hb, by positivity,
    fun t ht x ↦ (h.kernel ht x).trans_eq ?_⟩
  rw [heatError, zero_div, zero_add]
  ring

/-- `|u x|² = u² |x|²`. -/
theorem momentumSq_smul (u : ℝ) (x : Fin D → ℝ) :
    momentumSq (u • x) = u ^ 2 * momentumSq x := by
  simp [momentumSq, mul_sum, mul_pow]

namespace HasGaussianLimit

variable (h : HasGaussianLimit E b K)

include h

/-- At the position `√t x` the error is at most `K / t`:
`|(4π b t)^{D/2} p_t(√t x) - e^{-|x|² / (4 b)}| ≤ K / t`. -/
theorem diffusive {t : ℝ} (ht : 0 < t) (x : Fin D → ℝ) :
    ‖(heatScale D (b * t) : ℂ) * bandHeatKernel E t (√t • x) -
      (exp (-momentumSq x / (4 * b)) : ℂ)‖ ≤ K / t := by
  have hb := h.pos
  have he : -momentumSq (√t • x) / (4 * (b * t)) = -momentumSq x / (4 * b) := by
    rw [momentumSq_smul, sq_sqrt ht.le]
    field_simp
  simpa only [he] using h.error t ht (√t • x)

/-- `(4π b t)^{D/2} p_t(√t x) → e^{-|x|² / (4 b)}` as `t → ∞`. -/
theorem tendsto (x : Fin D → ℝ) :
    Tendsto (fun t : ℝ ↦ (heatScale D (b * t) : ℂ) * bandHeatKernel E t (√t • x))
      atTop (𝓝 (exp (-momentumSq x / (4 * b)) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ (tendsto_id.const_div_atTop K)
  exact (eventually_gt_atTop 0).mono fun _ ht ↦ h.diffusive ht x

/-- `(4π b t)^{D/2} p_t(0) → 1` as `t → ∞`. -/
theorem origin :
    Tendsto (fun t : ℝ ↦ (heatScale D (b * t) : ℂ) * bandHeatKernel E t 0)
      atTop (𝓝 1) := by
  simpa [momentumSq] using h.tendsto 0

end HasGaussianLimit

end LGT

end

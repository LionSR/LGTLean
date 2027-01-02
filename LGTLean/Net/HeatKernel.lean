/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatGaussian
import LGTLean.Net.HeatComparison

/-!
# The heat kernel of a band and its Gaussian limit

Let `E` be a continuous function of the momentum `k ∈ [-π, π]^D`, the dispersion of a band, whose
minimum in the estimates below is at `k = 0`. Its heat kernel, without the energy at rest, is

`K_t(x) = (2π)^{-D} ∫_{[-π, π]^D} e^{-t (E k - E 0)} e^{i k·x} dk`.

Suppose that on the cube `E k - E 0 ≥ 2 c b |k|²` and `|E k - E 0 - b |k|²| ≤ b (ε |k|² + A |k|⁴)`,
with `b > 0`, `0 < c ≤ 1/2` and `ε, A ≥ 0`. Then for all `t > 0` and all `x ∈ ℝ^D`

`|(4π b t)^{D/2} K_t(x) - e^{-|x|² / (4 b t)}| ≤ c^{-D/2} (ε / c + (4 A / c² + 1 / c) / (b t))`.

For `ε = 0` the error is of order `1 / t`, uniformly in `x`. The constant in parentheses is
`LGT.heatError c ε A (b t)`; the pointwise estimate of the integrand is that of
`LGTLean/Net/HeatComparison.lean`, and its integral is a Gaussian one.

## Main definitions

* `LGT.HasHeatEstimate`: the hypotheses on `E`.
* `LGT.heatIntegral`, `LGT.bandHeatKernel`, `LGT.heatScale`: the integral, `K_t(x)` and
  `(4π r)^{D/2}`.

## Main results

* `LGT.HasHeatEstimate.kernel`: the displayed estimate.
-/

open Finset Real Filter MeasureTheory

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ}

/-- The continuous dispersion `E` satisfies `E k - E 0 ≥ 2 c b |k|²` and
`|E k - E 0 - b |k|²| ≤ b (ε |k|² + A |k|⁴)` for `k ∈ [-π, π]^D`, with `b > 0`, `0 < c ≤ 1/2`,
`ε ≥ 0` and `A ≥ 0`. -/
structure HasHeatEstimate (E : (Fin D → ℝ) → ℝ) (b c ε A : ℝ) : Prop where
  /-- The dispersion is continuous. -/
  continuous : Continuous E
  /-- The coefficient `b` of `|k|²` is positive. -/
  pos : 0 < b
  /-- The constant `c` is positive. -/
  decay : 0 < c
  /-- The constant `c` is at most `1/2`. -/
  small : 2 * c ≤ 1
  /-- The relative error `ε` of the quadratic term is nonnegative. -/
  relative : 0 ≤ ε
  /-- The constant `A` of the quartic error is nonnegative. -/
  fourth : 0 ≤ A
  /-- The quadratic lower bound on the cube. -/
  lower : ∀ k ∈ brillouinZone D, 2 * c * b * momentumSq k ≤ E k - E 0
  /-- The approximation by `b |k|²` on the cube. -/
  approx : ∀ k ∈ brillouinZone D, |E k - E 0 - b * momentumSq k| ≤
    b * (ε * momentumSq k + A * (momentumSq k) ^ 2)

/-- The integral `∫ e^{-t (E k - E 0)} e^{i k·x} dk` over the cube `[-π, π]^D`. -/
def heatIntegral (E : (Fin D → ℝ) → ℝ) (t : ℝ) (x : Fin D → ℝ) : ℂ :=
  ∫ k in brillouinZone D, (exp (-(t * (E k - E 0))) : ℂ) * heatPhase x k

/-- The heat kernel `(2π)^{-D} ∫ e^{-t (E k - E 0)} e^{i k·x} dk` of the band, with the integral
over `[-π, π]^D`. -/
def bandHeatKernel (E : (Fin D → ℝ) → ℝ) (t : ℝ) (x : Fin D → ℝ) : ℂ :=
  heatIntegral E t x / ((2 * π) ^ D : ℝ)

/-- The factor `(4π r)^{D/2}`, with `r = b t` in the applications. -/
def heatScale (D : ℕ) (r : ℝ) := (4 * π * r) ^ ((D : ℝ) / 2)

/-- For `r > 0`, `(4π r)^{D/2}` times the Gaussian integral `(π / r)^{D/2}` is `(2π)^D`. -/
theorem heatScale_mul_volume {r : ℝ} (hr : 0 < r) :
    heatScale D r * gaussianVolume D r = (2 * π) ^ D := by
  rw [heatScale, gaussianVolume, ← Real.mul_rpow (by positivity) (by positivity),
    show 4 * π * r * (π / r) = (2 * π) ^ (2 : ℝ) by
      rw [Real.rpow_two]
      field_simp
      ring,
    ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]

namespace HasHeatEstimate

variable {E : (Fin D → ℝ) → ℝ} {b c ε A t : ℝ} (h : HasHeatEstimate E b c ε A)

include h

/-- For `t > 0`, the integrand of the heat kernel, extended by zero outside the cube, differs from
`e^{-b t |k|²} e^{i k·x}` by at most `heatError c ε A (b t) * e^{-c b t |k|²}`, for every `k ∈ ℝ^D`.
-/
theorem pointwise (ht : 0 < t) (x k : Fin D → ℝ) :
    ‖(brillouinZone D).indicator
        (fun u ↦ (exp (-(t * (E u - E 0))) : ℂ) * heatPhase x u) k -
      (exp (-(b * t * momentumSq k)) : ℂ) * heatPhase x k‖ ≤
    heatError c ε A (b * t) * exp (-(c * (b * t) * momentumSq k)) := by
  have hr := mul_pos h.pos ht
  by_cases hk : k ∈ brillouinZone D
  · rw [Set.indicator_of_mem hk, ← sub_mul, norm_mul, norm_heatPhase, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine heat_error_inside h.decay h.small h.relative h.fourth hr (momentumSq_nonneg _) ?_ ?_
    · linarith [mul_le_mul_of_nonneg_left (h.lower k hk) ht.le]
    · rw [show t * (E k - E 0) - b * t * momentumSq k =
          t * (E k - E 0 - b * momentumSq k) by ring, abs_mul, abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left (h.approx k hk) ht.le).trans_eq (by ring)
  · rw [Set.indicator_of_notMem hk, zero_sub, norm_neg, norm_mul, norm_heatPhase, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact heat_error_outside h.decay h.small h.relative h.fourth hr (momentumSq_outside hk)

/-- For `t > 0`, `heatIntegral E t x` differs from `(π / (b t))^{D/2} e^{-|x|² / (4 b t)}` by at
most `heatError c ε A (b t) * (π / (c b t))^{D/2}`. -/
theorem integral (ht : 0 < t) (x : Fin D → ℝ) :
    ‖heatIntegral E t x - (gaussianVolume D (b * t) : ℂ) *
      (exp (-momentumSq x / (4 * (b * t))) : ℂ)‖ ≤
      heatError c ε A (b * t) * gaussianVolume D (c * (b * t)) := by
  have hr := mul_pos h.pos ht
  have hc := mul_pos h.decay hr
  have hs : MeasurableSet (brillouinZone D) := Metric.isClosed_closedBall.measurableSet
  have he := h.continuous
  have hi : Integrable ((brillouinZone D).indicator
      (fun k ↦ (exp (-(t * (E k - E 0))) : ℂ) * heatPhase x k)) := by
    rw [integrable_indicator_iff hs]
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (Continuous.continuousOn (by fun_prop))
  rw [heatIntegral, ← integral_indicator hs, ← integral_gaussian_phase hr,
    ← integral_sub hi (integrable_gaussian_phase hr _), ← integral_momentum_gaussian hc,
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((integrable_momentum_gaussian hc).const_mul _) (Eventually.of_forall (h.pointwise ht x))

/-- **Gaussian limit of the heat kernel.** For all `t > 0` and `x ∈ ℝ^D`, `|(4π b t)^{D/2} K_t(x) -
e^{-|x|² / (4 b t)}| ≤ heatError c ε A (b t) / c^{D/2}`, where `K_t` is the heat kernel of the band.
-/
theorem kernel (ht : 0 < t) (x : Fin D → ℝ) :
    ‖(heatScale D (b * t) : ℂ) * bandHeatKernel E t x -
      (exp (-momentumSq x / (4 * (b * t))) : ℂ)‖ ≤
      heatError c ε A (b * t) / c ^ ((D : ℝ) / 2) := by
  have hr := mul_pos h.pos ht
  have hv := gaussianVolume_pos (D := D) hr
  have hn : (heatScale D (b * t) : ℂ) ≠ 0 := by unfold heatScale; positivity
  rw [bandHeatKernel, ← heatScale_mul_volume hr, Complex.ofReal_mul, mul_div_assoc',
    mul_div_mul_left _ _ hn, div_sub' (Complex.ofReal_ne_zero.mpr hv.ne'),
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv, div_le_iff₀ hv]
  refine (h.integral ht x).trans_eq ?_
  rw [gaussianVolume_scale hr h.decay]
  ring

end HasHeatEstimate

end LGT

end

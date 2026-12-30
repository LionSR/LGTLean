/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatGaussian
import LGTLean.Net.HeatComparison

/-!
# A quantitative Gaussian limit for a single band

Subtract the exact rest energy. The heat multiplier of the lowest
dispersion can be compared to a Gaussian at all positive times, with
error uniform in the Fourier variable. This is the scalar propagation
kernel of a band, without any matrix-valued form factor. The method
and estimates belong in QICLean.
-/

open Finset Real Filter MeasureTheory

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ}

/-- The dispersion above the rest energy is bounded below by a quadratic
and approximated by `b |k|²`, with an optional relative error `ε`. -/
structure HasHeatEstimate (E : (Fin D → ℝ) → ℝ) (b c ε A : ℝ) : Prop where
  continuous : Continuous E
  pos : 0 < b
  decay : 0 < c
  small : 2 * c ≤ 1
  relative : 0 ≤ ε
  fourth : 0 ≤ A
  lower : ∀ k ∈ brillouinZone D, 2 * c * b * momentumSq k ≤ E k - E 0
  approx : ∀ k ∈ brillouinZone D, |E k - E 0 - b * momentumSq k| ≤
    b * (ε * momentumSq k + A * (momentumSq k) ^ 2)

/-- Fourier integral in the principal chart with the rest energy removed. -/
def heatIntegral (E : (Fin D → ℝ) → ℝ) (t : ℝ) (x : Fin D → ℝ) : ℂ :=
  ∫ k in brillouinZone D, (exp (-(t * (E k - E 0))) : ℂ) * heatPhase x k

/-- Probability-Haar normalization of the integral. -/
def bandHeatKernel (E : (Fin D → ℝ) → ℝ) (t : ℝ) (x : Fin D → ℝ) : ℂ :=
  heatIntegral E t x / ((2 * π) ^ D : ℝ)

/-- Heat kernel scale `(4πbt)^(D/2)`, with `r = bt`. -/
def heatScale (D : ℕ) (r : ℝ) := (4 * π * r) ^ ((D : ℝ) / 2)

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

/-- **Uniform in position**, with separate quadratic and quartic errors. -/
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

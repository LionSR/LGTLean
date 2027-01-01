/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatKernel

/-!
# Diffusive scaling of the band kernel

The parabolically rescaled kernels converge uniformly in position to
a Gaussian with the certified kinetic coefficient. The error is at most
a constant divided by time. This file belongs in QICLean.
-/

open Finset Real Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ}

/-- Uniform Gaussian approximation including its rate at fixed band. -/
structure HasGaussianLimit (E : (Fin D → ℝ) → ℝ) (b K : ℝ) : Prop where
  pos : 0 < b
  constant_pos : 0 < K
  error : ∀ t : ℝ, 0 < t → ∀ x,
    ‖(heatScale D (b * t) : ℂ) * bandHeatKernel E t x -
      (exp (-momentumSq x / (4 * (b * t))) : ℂ)‖ ≤ K / t

variable {E : (Fin D → ℝ) → ℝ} {b c A K : ℝ}

/-- Exact kinetic coefficient implies an inverse-time error. -/
theorem HasHeatEstimate.gaussian_limit (h : HasHeatEstimate E b c 0 A) :
    ∃ K, HasGaussianLimit E b K := by
  have hc := h.decay
  have hb := h.pos
  have hA := h.fourth
  refine ⟨(4 * A / c ^ 2 + 1 / c) / b / c ^ ((D : ℝ) / 2), hb, by positivity,
    fun t ht x ↦ (h.kernel ht x).trans_eq ?_⟩
  rw [heatError, zero_div, zero_add]
  ring

theorem momentumSq_smul (u : ℝ) (x : Fin D → ℝ) :
    momentumSq (u • x) = u ^ 2 * momentumSq x := by
  simp [momentumSq, mul_sum, mul_pow]

namespace HasGaussianLimit

variable (h : HasGaussianLimit E b K)

include h

theorem diffusive {t : ℝ} (ht : 0 < t) (x : Fin D → ℝ) :
    ‖(heatScale D (b * t) : ℂ) * bandHeatKernel E t (√t • x) -
      (exp (-momentumSq x / (4 * b)) : ℂ)‖ ≤ K / t := by
  have hb := h.pos
  have he : -momentumSq (√t • x) / (4 * (b * t)) = -momentumSq x / (4 * b) := by
    rw [momentumSq_smul, sq_sqrt ht.le]
    field_simp
  simpa only [he] using h.error t ht (√t • x)

theorem tendsto (x : Fin D → ℝ) :
    Tendsto (fun t : ℝ ↦ (heatScale D (b * t) : ℂ) * bandHeatKernel E t (√t • x))
      atTop (𝓝 (exp (-momentumSq x / (4 * b)) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ (tendsto_id.const_div_atTop K)
  exact (eventually_gt_atTop 0).mono fun _ ht ↦ h.diffusive ht x

/-- Exact leading constant of the on-site return amplitude. -/
theorem origin :
    Tendsto (fun t : ℝ ↦ (heatScale D (b * t) : ℂ) * bandHeatKernel E t 0)
      atTop (𝓝 1) := by
  simpa [momentumSq] using h.tendsto 0

end HasGaussianLimit

end LGT

end

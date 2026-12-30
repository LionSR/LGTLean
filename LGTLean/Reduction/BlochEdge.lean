/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.QuadraticDensity
import LGTLean.Reduction.BlochPeriod
import LGTLean.Reduction.BlochCurvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The integrated density of states at a quadratic minimum

Divide the excess energy by `r²` and momentum by `r`. On each
fixed ray the limit is half the second derivative of the lowest
energy. The volume cut out by this expression at height one is
the leading coefficient of the integrated density of states.
The measure convention is Lebesgue measure on one period cube.
-/

open Filter MeasureTheory Set Topology Real

noncomputable section

namespace LGT

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
  {M : (Fin D → ℂ) → Matrix Q Q ℂ} {E : (Fin D → ℝ) → ℝ} {c₁ c₂ : ℝ}

/-- The volume in momentum space determined by the directional
second derivatives at rest. The sublevel height for the second
derivative is two because the Taylor coefficient includes a half. -/
def blochEdgeVolume (E : (Fin D → ℝ) → ℝ) : ℝ :=
  volume.real {v : Fin D → ℝ | deriv (deriv (fun t : ℝ ↦ E (t • v))) 0 / 2 ≤ 1}

private theorem norm_sq_le_sum_sq (k : Fin D → ℝ) : ‖k‖ ^ 2 ≤ ∑ i, k i ^ 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun i ↦ k i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

theorem HasQuadraticMinimum.blochEdgeVolume_pos (h : HasQuadraticMinimum M E c₁ c₂)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16))) :
    0 < blochEdgeVolume E := by
  have hc := h.lower_pos
  have hd := h.upper_pos
  unfold blochEdgeVolume
  refine real_volume_unit_sublevel_pos volume (c := c₁ / 2) (C := c₂ * (D + 1) / 2)
    (by positivity) (by positivity) ?_ ?_
  · intro v
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq v) hc.le).trans (h.curvature hM v).2.1)
      (by norm_num)
  · intro v
    rw [div_mul_eq_mul_div, mul_assoc]
    refine div_le_div_of_nonneg_right ((h.curvature hM v).2.2.trans
      (mul_le_mul_of_nonneg_left ?_ hd.le)) (by norm_num)
    calc
      _ ≤ ∑ _ : Fin D, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      _ = D * ‖v‖ ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simp) (sq_nonneg _)

/-- A quadratic lower bound on the kinetic term for centred momenta. -/
theorem norm_sq_le_momentumWeight {k : Fin D → ℝ}
    (hk : k ∈ Icc (fun _ ↦ -π) (fun _ ↦ π)) :
    2 / π ^ 2 * ‖k‖ ^ 2 ≤ momentumWeight k := by
  refine (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq k) (by positivity : 0 ≤ 2 / π ^ 2)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ le_sub_comm.2
    (cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hk.1 i, hk.2 i⟩))

/-- The sublevel weight of the lowest energy, with no sum over
other levels. The asymptotic coefficient is exact. -/
theorem HasQuadraticMinimum.tendsto_blochLevelMeasure_edge
    (h : HasQuadraticMinimum M E c₁ c₂)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (hf : Measurable E)
    (hp : ∀ k (n : Fin D → ℤ), E (fun i ↦ k i + 2 * π * n i) = E k) :
    Tendsto (fun r : ℝ ↦ (blochLevelMeasure E).real (Iic (E 0 + r ^ 2)) / r ^ D)
      (𝓝[>] 0) (𝓝 (blochEdgeVolume E)) := by
  let K : Set (Fin D → ℝ) := Icc (fun _ ↦ -π) (fun _ ↦ π)
  have hK : K ∈ 𝓝 (0 : Fin D → ℝ) := by
    refine mem_of_superset (Metric.ball_mem_nhds _ pi_pos) fun k hk ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hk
    have hu (i : Fin D) : |k i| ≤ π := (norm_le_pi_norm k i).trans hk.le
    exact ⟨fun i ↦ (abs_le.mp (hu i)).1, fun i ↦ (abs_le.mp (hu i)).2⟩
  have hc := h.lower_pos
  have ht := tendsto_volume_sublevel_div_pow volume hf measurableSet_Icc hK
    (c := c₁ * (2 / π ^ 2)) (by positivity)
    (fun k hk ↦ by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (norm_sq_le_momentumWeight hk) hc.le).trans (h.lower k))
    (h.tendsto_sub_div_sq hM)
  rw [Module.finrank_pi, Fintype.card_fin] at ht
  refine ht.congr fun r ↦ ?_
  rw [blochLevelMeasure_eq_map_centered hf hp, Measure.real_def, Measure.real_def,
    Measure.map_apply hf measurableSet_Iic, Measure.restrict_apply (hf measurableSet_Iic)]
  rfl

end LGT

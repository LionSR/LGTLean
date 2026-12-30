/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sublevel volumes near a quadratic minimum

Suppose an energy grows at least quadratically and has a limit
after division by the square of the distance parameter along
each ray. Rescaling the energy window by `r²` and momentum by
`r` gives an exact volume asymptotic. Pointwise limits on rays
suffice because the limiting unit level set is null by dilation.
We do not require a smooth choice of eigenvectors.
-/

open Filter MeasureTheory Metric Set Topology

noncomputable section

namespace LGT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {F Q : X → ℝ} {μ : Measure X} [μ.IsAddHaarMeasure]

/-- Every measurable function homogeneous of degree two under
positive dilations has a null unit level set. -/
theorem measure_unit_level_eq_zero (hQ : Measurable Q)
    (hh : ∀ a : ℝ, 0 < a → ∀ v, Q (a • v) = a ^ 2 * Q v) :
    μ {v | Q v = 1} = 0 := by
  by_contra h₀
  have hc := (Measure.countable_meas_level_set_pos (μ := μ) hQ).measure_zero volume
  suffices volume (Ioo (0 : ℝ) 1) = 0 by simp [Real.volume_Ioo] at this
  refine measure_mono_null (fun r hr ↦ ?_) hc
  change 0 < μ {v | Q v = r}
  by_contra! h
  have hpos := Real.sqrt_pos.2 hr.1
  have hsub : {v | Q v = 1} ⊆ (fun v ↦ Real.sqrt r • v) ⁻¹' {v | Q v = r} := by
    intro v hv
    change Q v = 1 at hv
    change Q (Real.sqrt r • v) = r
    rw [hh _ hpos, Real.sq_sqrt hr.1.le, hv, mul_one]
  apply h₀
  refine measure_mono_null hsub ?_
  rw [Measure.addHaar_preimage_smul _ hpos.ne', nonpos_iff_eq_zero.mp h, mul_zero]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem homogeneous_of_ray_limit
    (hl : ∀ v, Tendsto (fun r : ℝ ↦ (F (r • v) - F 0) / r ^ 2) (𝓝[>] 0) (𝓝 (Q v)))
    (a : ℝ) (ha : 0 < a) (v : X) : Q (a • v) = a ^ 2 * Q v := by
  have h : Tendsto (fun r : ℝ ↦ r * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.mul continuous_const |>.tendsto (0 : ℝ)) :
          Tendsto (fun r : ℝ ↦ r * a) (𝓝[>] 0) (𝓝 (0 * a)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hr ha
  refine tendsto_nhds_unique (hl (a • v)) ((((hl v).comp h).const_mul (a ^ 2)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_apply, smul_smul]
  field_simp

/-- A quadratic limit along rays is measurable and its unit
level set has Haar measure zero. -/
theorem measurable_ray_limit (μ : Measure X) [μ.IsAddHaarMeasure] (hF : Measurable F)
    (hl : ∀ v, Tendsto (fun r : ℝ ↦ (F (r • v) - F 0) / r ^ 2) (𝓝[>] 0) (𝓝 (Q v))) :
    Measurable Q ∧ ∀ᵐ v ∂μ, Q v ≠ 1 := by
  have hQ : Measurable Q := measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ))
    (f := fun r v ↦ (F (r • v) - F 0) / r ^ 2)
    (fun _ ↦ by fun_prop) (tendsto_pi_nhds.2 hl)
  have ha : ∀ᵐ v ∂μ, Q v ≠ 1 := by
    simpa [ae_iff] using measure_unit_level_eq_zero (μ := μ) hQ (homogeneous_of_ray_limit hl)
  exact ⟨hQ, ha⟩

/-- The sublevel volume in a measurable neighbourhood `K` of the
minimum, at excess energy `r²`. Its leading coefficient is the
volume of the unit sublevel set of the directional limit `Q`. -/
theorem tendsto_volume_sublevel_div_pow (μ : Measure X) [μ.IsAddHaarMeasure]
    (hF : Measurable F) {K : Set X} (hK : MeasurableSet K) (h₀ : K ∈ 𝓝 (0 : X))
    {c : ℝ} (hc : 0 < c) (hb : ∀ x ∈ K, c * ‖x‖ ^ 2 ≤ F x - F 0)
    (hl : ∀ v, Tendsto (fun r : ℝ ↦ (F (r • v) - F 0) / r ^ 2) (𝓝[>] 0) (𝓝 (Q v))) :
    Tendsto (fun r : ℝ ↦ μ.real ({x | F x ≤ F 0 + r ^ 2} ∩ K) / r ^ Module.finrank ℝ X)
      (𝓝[>] 0) (𝓝 (μ.real {v | Q v ≤ 1})) := by
  let T (r : ℝ) := {x | F x ≤ F 0 + r ^ 2} ∩ K
  let W (r : ℝ) := (fun v ↦ r • v) ⁻¹' T r
  let B := closedBall (0 : X) (Real.sqrt (1 / c))
  have hm (r : ℝ) : MeasurableSet (W r) :=
    (measurable_const.smul measurable_id) ((measurableSet_le hF measurable_const).inter hK)
  have he (r : ℝ) (hr : 0 < r) (v : X) :
      v ∈ W r ↔ (F (r • v) - F 0) / r ^ 2 ≤ 1 ∧ r • v ∈ K := by
    simp only [W, T, mem_preimage, mem_inter_iff, mem_ofPred_eq,
      div_le_iff₀ (sq_pos_of_pos hr), one_mul, sub_le_iff_le_add, add_comm]
  have hsub (r : ℝ) (hr : 0 < r) : W r ⊆ B := by
    intro v hv
    have hu := (he r hr v).1 hv
    have ht := (hb _ hu.2).trans ((div_le_iff₀ (sq_pos_of_pos hr)).1 hu.1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, one_mul] at ht
    rw [mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).2 ?_)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    linarith only [ht]
  obtain ⟨hQ, ha⟩ := measurable_ray_limit μ hF hl
  have hInt : Integrable (B.indicator (1 : X → ℝ)) μ :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have ht : Tendsto (fun r ↦ ∫ v, (W r).indicator (1 : X → ℝ) v ∂μ) (𝓝[>] 0)
      (𝓝 (∫ v, {v | Q v ≤ 1}.indicator (1 : X → ℝ) v ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hInt ?_
    · exact Eventually.of_forall fun r ↦ (measurable_one.indicator (hm r)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards with v
      by_cases hv : v ∈ W r
      · simp [hv, hsub r hr hv]
      · simp [hv, Set.indicator]
        split <;> norm_num
    · filter_upwards [ha] with v hv
      have hk : ∀ᶠ r : ℝ in 𝓝[>] 0, r • v ∈ K := by
        have h : Continuous (fun r : ℝ ↦ r • v) := by fun_prop
        exact (h.continuousWithinAt.tendsto.eventually (by simpa using h₀))
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · filter_upwards [self_mem_nhdsWithin, hk, (hl v).eventually (gt_mem_nhds hlt)]
          with r hr h₁ h₂
        simp [hlt.le, (he r hr v).2 ⟨le_of_lt h₂, h₁⟩]
      · filter_upwards [self_mem_nhdsWithin, (hl v).eventually (lt_mem_nhds hgt)] with r hr h₂
        have hu : v ∉ W r := fun hv ↦ (not_le_of_gt h₂) ((he r hr v).1 hv).1
        simp [hu, hgt.not_ge]
  rw [integral_indicator_one (measurableSet_le hQ measurable_const)] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [integral_indicator_one (hm r), Measure.real_def]
  unfold W
  rw [Measure.addHaar_preimage_smul _ hr.ne', ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (abs_nonneg _), abs_of_pos (by positivity), inv_mul_eq_div]
  rfl

omit [BorelSpace X] in
/-- Two-sided quadratic comparisons put the leading coefficient
strictly between zero and infinity. -/
theorem real_volume_unit_sublevel_pos (μ : Measure X) [μ.IsAddHaarMeasure]
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ v, c * ‖v‖ ^ 2 ≤ Q v) (hu : ∀ v, Q v ≤ C * ‖v‖ ^ 2) :
    0 < μ.real {v | Q v ≤ 1} := by
  refine ENNReal.toReal_pos ?_ ?_
  · refine (lt_of_lt_of_le (Metric.measure_ball_pos μ 0
      (by positivity : 0 < Real.sqrt (1 / C))) (measure_mono ?_)).ne'
    intro v hv
    rw [mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀ hC] at hv
    exact (hu v).trans (by rw [mul_comm]; exact hv.le)
  · refine (measure_mono (t := closedBall (0 : X) (Real.sqrt (1 / c))) ?_ |>.trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).2 ?_)
    rw [mul_comm]
    exact (hl v).trans hv

end LGT

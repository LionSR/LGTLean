/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# The mass of shrinking intervals under weak convergence

Let probability measures `μ_i` on `ℝ` converge weakly to `ν`, and let `r_i → 0`. If `ν {c} = 0`,
then `μ_i [c - r_i, c + r_i] → 0`. If `ν` has no atoms, the convergence is uniform in the centre:
`sup_c μ_i [c - r_i, c + r_i] → 0`. For the second statement consider the difference of two
independent samples of `μ_i`: the square of the mass of an interval of half-width `r_i` is at most
the probability that the difference is at most `2 r_i`, and this tends to the probability under
`ν × ν` that the two samples are equal, which is zero.

## Main results

* `ManyBody.tendsto_measure_shrinking`: the statement for a fixed centre.
* `ManyBody.tendsto_sup_measure_shrinking`: the uniform statement.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

noncomputable section

namespace ManyBody

variable {I : Type*} {l : Filter I} {μ : I → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}

/-- If `μ_i → ν` weakly, `ν {c} = 0` and `r_i → 0`, then `μ_i [c - r_i, c + r_i] → 0`. -/
theorem tendsto_measure_shrinking (h : Tendsto μ l (𝓝 ν))
    {c : ℝ} (hc : (ν : Measure ℝ) {c} = 0) {r : I → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i ↦ (μ i : Measure ℝ) (closedBall c (r i))) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨U, hu, ho, hm⟩ := Set.exists_isOpen_lt_of_lt {c} ε (hc.trans_lt hε)
  obtain ⟨δ, hδ, hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hu (mem_singleton c)))
  have h₀ := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
    isClosed_closedBall).trans_lt ((measure_mono hs).trans_lt hm)
  filter_upwards [hr.eventually (gt_mem_nhds hδ), eventually_lt_of_limsup_lt h₀] with i hi hi'
  exact (measure_mono (closedBall_subset_closedBall (le_of_lt hi))).trans hi'.le

/-- If `μ_i → ν` weakly, `ν` has no atoms and `r_i → 0`, then `sup_c μ_i [c - r_i, c + r_i] → 0`. -/
theorem tendsto_sup_measure_shrinking (h : Tendsto μ l (𝓝 ν))
    (hc : ∀ c, (ν : Measure ℝ) {c} = 0) {r : I → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i ↦ ⨆ c : ℝ, (μ i : Measure ℝ) (closedBall c (r i))) l (𝓝 0) := by
  let d := fun p : ℝ × ℝ ↦ dist p.1 p.2
  have hd : Continuous d := continuous_fst.dist continuous_snd
  have h₁ : Tendsto (fun i ↦ (μ i).prod (μ i)) l (𝓝 (ν.prod ν)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (h.prodMk_nhds h)
  have h₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h₁ hd
  have h₃ : ((ν.prod ν).map d : Measure ℝ) {0} = 0 := by
    rw [ProbabilityMeasure.map_apply' _ hd.measurable.aemeasurable (measurableSet_singleton _),
      ProbabilityMeasure.toMeasure_prod]
    refine Measure.measure_prod_null_of_ae_null (hd.measurable (measurableSet_singleton _))
      (Eventually.of_forall fun x ↦ ?_)
    refine measure_mono_null ?_ (hc x)
    exact fun y hy ↦ (dist_eq_zero.mp (show dist x y = 0 from hy)).symm
  have ht := tendsto_measure_shrinking h₂ h₃ (show Tendsto (fun i ↦ r i + r i) l (𝓝 0) by
    simpa only [add_zero] using hr.add hr)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hε' : 0 < ε ^ 2 := pos_iff_ne_zero.mpr (pow_ne_zero _ hε.ne')
  filter_upwards [ht.eventually (gt_mem_nhds hε')] with i hi
  refine iSup_le fun c ↦ ?_
  by_contra! hlt
  have h₄ : ε ^ 2 ≤ (μ i : Measure ℝ) (closedBall c (r i)) *
      (μ i : Measure ℝ) (closedBall c (r i)) :=
    (sq ε).le.trans (mul_le_mul hlt.le hlt.le bot_le bot_le)
  rw [← Measure.prod_prod] at h₄
  apply (not_le_of_gt hi)
  rw [ProbabilityMeasure.map_apply' _ hd.measurable.aemeasurable measurableSet_closedBall,
    ProbabilityMeasure.toMeasure_prod]
  refine h₄.trans (measure_mono fun p hp ↦ ?_)
  rw [Set.mem_preimage, mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (dist_triangle_right p.1 p.2 c).trans (add_le_add hp.1 hp.2)

end ManyBody

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMeasureLimit

/-!
# Counting entries at a regular lower edge

When the limiting measure is absolutely continuous below a cutoff,
all cumulative counts converge below that cutoff. This identifies
the iterated limit at the lower edge from the sublevel asymptotic
of the limiting measure.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace LGT

variable {m : ℕ → ℕ} {w : ℕ → ℝ} {E : ∀ i, Fin (m i) → ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {u : ℝ}

/-- Count entries up to any energy in the region of absolute continuity. -/
theorem IsEnergyMeasureLimit.count_le (h : IsEnergyMeasureLimit w E ν)
    (hac : ν.restrict (Iio u) ≪ volume) {z : ℝ} (hz : z < u) :
    Tendsto (fun i ↦ w i * {j | E i j ≤ z}.ncard) atTop (𝓝 (ν.real (Iic z))) := by
  refine h.count (s := Iic z) measurableSet_Iic ?_
  rw [frontier_Iic]
  have h₀ := hac (measure_singleton z (μ := volume))
  rwa [Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.2 (singleton_subset_iff.2 (mem_Iio.2 hz))] at h₀

/-- Take the thermodynamic limit first and then shrink the window.
The inner limits exist for all sufficiently small positive radii by
`IsEnergyMeasureLimit.count_le`. -/
theorem IsEnergyMeasureLimit.tendsto_count_edge (h : IsEnergyMeasureLimit w E ν)
    (hac : ν.restrict (Iio u) ≪ volume) {a V : ℝ} (ha : a < u) {D : ℕ}
    (ht : Tendsto (fun r : ℝ ↦ ν.real (Iic (a + r ^ 2)) / r ^ D)
      (𝓝[>] 0) (𝓝 V)) :
    Tendsto (fun r : ℝ ↦ (limUnder atTop (fun i ↦ w i * {j | E i j ≤ a + r ^ 2}.ncard)) /
      r ^ D) (𝓝[>] 0) (𝓝 V) := by
  have hc : Continuous (fun r : ℝ ↦ a + r ^ 2) := by fun_prop
  have hl : Tendsto (fun r : ℝ ↦ a + r ^ 2) (𝓝[>] 0) (𝓝 a) := by
    simpa using hc.continuousWithinAt.tendsto (s := Ioi (0 : ℝ)) (x := 0)
  refine ht.congr' ?_
  filter_upwards [hl.eventually (gt_mem_nhds ha)] with r hr
  rw [(h.count_le hac (z := a + r ^ 2) hr).limUnder_eq]

end LGT

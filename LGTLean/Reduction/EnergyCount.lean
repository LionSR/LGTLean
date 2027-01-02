/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMeasureLimit

/-!
# Counting energies at the lower edge of a limiting distribution

For each `i` let `E i` be a finite list of real numbers and `w i` a weight, and let `ν` be a finite
measure with `w i ∑_j f (E i j) → ∫ f dν` for every bounded measurable `f` that is continuous
`ν`-almost everywhere (`IsEnergyMeasureLimit w E ν`, `LGTLean/Reduction/BlochMeasureLimit.lean`). If
`ν` is absolutely continuous below `u`, then for every `z < u` the weighted number of the entries
`≤ z` converges to `ν (-∞, z]`. Consequently, if `ν (-∞, a + r²] / r^D → V` as `r → 0`, the same
limit holds for the limits `i → ∞` of the weighted counts.

## Main results

* `LGT.IsEnergyMeasureLimit.count_le`, `LGT.IsEnergyMeasureLimit.tendsto_count_edge`.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace LGT

variable {m : ℕ → ℕ} {w : ℕ → ℝ} {E : ∀ i, Fin (m i) → ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {u : ℝ}

/-- If the limiting measure is absolutely continuous below `u`, the weighted number of entries `≤ z`
converges to `ν (-∞, z]` for every `z < u`. -/
theorem IsEnergyMeasureLimit.count_le (h : IsEnergyMeasureLimit w E ν)
    (hac : ν.restrict (Iio u) ≪ volume) {z : ℝ} (hz : z < u) :
    Tendsto (fun i ↦ w i * {j | E i j ≤ z}.ncard) atTop (𝓝 (ν.real (Iic z))) := by
  refine h.count (s := Iic z) measurableSet_Iic ?_
  rw [frontier_Iic]
  have h₀ := hac (measure_singleton z (μ := volume))
  rwa [Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.2 (singleton_subset_iff.2 (mem_Iio.2 hz))] at h₀

/-- Let `a < u`, and let `c(r)` be the limit `i → ∞` of the weighted number of entries `≤ a + r²`,
which exists for small `r` by `IsEnergyMeasureLimit.count_le`. If `ν (-∞, a + r²] / r^D → V` as
`r → 0⁺`, then `c(r) / r^D → V`. -/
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

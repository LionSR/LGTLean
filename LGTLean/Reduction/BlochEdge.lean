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
# The density of states at a quadratic minimum of the lowest level

Let `E` be the lowest level of a family `M` of matrices on `ℝ^D`, holomorphic in the strip
`momentumStrip (1/16)`, with a quadratic minimum at zero (`HasQuadraticMinimum M E c₁ c₂`,
`LGTLean/Reduction/BlochQuadraticMinimum.lean`), measurable and `2π`-periodic. Then

    r^{-D} |{k ∈ [0, 2π]^D : E k ≤ E 0 + r²}| → |{v ∈ ℝ^D : ∂_v² E(0) / 2 ≤ 1}|    (r → 0⁺).

One substitutes `k = r v` in the centred cube; for each `v` the quotient `(E (r v) - E 0) / r²`
converges, and the bound `c₁ ∑_μ (1 - cos k_μ)` confines `v` to a bounded set.

## Main definitions

* `LGT.blochEdgeVolume`: the volume on the right.

## Main results

* `LGT.HasQuadraticMinimum.tendsto_blochLevelMeasure_edge`,
  `LGT.HasQuadraticMinimum.blochEdgeVolume_pos`.
-/

open Filter MeasureTheory Set Topology Real

noncomputable section

namespace LGT

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
  {M : (Fin D → ℂ) → Matrix Q Q ℂ} {E : (Fin D → ℝ) → ℝ} {c₁ c₂ : ℝ}

/-- The volume of the set of the `v ∈ ℝ^D` with `∂_v² E(0) / 2 ≤ 1`, where `∂_v²` is the second
derivative in the direction `v`. -/
def blochEdgeVolume (E : (Fin D → ℝ) → ℝ) : ℝ :=
  volume.real {v : Fin D → ℝ | deriv (deriv (fun t : ℝ ↦ E (t • v))) 0 / 2 ≤ 1}

private theorem norm_sq_le_sum_sq (k : Fin D → ℝ) : ‖k‖ ^ 2 ≤ ∑ i, k i ^ 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun i ↦ k i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

/-- At a quadratic minimum of a holomorphic family this volume is positive. -/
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

/-- In the cube `[-π, π]^D`, `∑_μ (1 - cos k_μ) ≥ (2/π²) ‖k‖²` in the maximum norm. -/
theorem norm_sq_le_momentumWeight {k : Fin D → ℝ}
    (hk : k ∈ Icc (fun _ ↦ -π) (fun _ ↦ π)) :
    2 / π ^ 2 * ‖k‖ ^ 2 ≤ momentumWeight k := by
  refine (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq k) (by positivity : 0 ≤ 2 / π ^ 2)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ le_sub_comm.2
    (cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hk.1 i, hk.2 i⟩))

/-- **The density of states of the lowest level at its minimum.** The volume of the momenta in a
period cube with `E k ≤ E 0 + r²`, divided by `r^D`, converges to `blochEdgeVolume E` as `r → 0⁺`.
-/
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

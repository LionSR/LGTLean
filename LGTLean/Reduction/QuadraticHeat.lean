/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatLimit
import LGTLean.Reduction.QuadraticBand

/-!
# Bounds on a quadratic band edge for the heat kernel

Let `E` be a continuous lowest level with a quadratic band edge (`IsQuadraticBand M E w η`,
`LGTLean/Reduction/QuadraticBand.lean`) and `b = w (2 - 2/D)`. This file proves for `k` in the
Brillouin zone `[-π, π]^D`

    (4 (1 - η) / π²) b |k|² ≤ E(k) - E(0),
    |E(k) - E(0) - b |k|²| ≤ b (η |k|² + |k|⁴).

These are the hypotheses `HasHeatEstimate E b c η 1`, `c = 2 (1 - η) / π²`, of the Gaussian bounds
on the heat kernel of `E` in `LGTLean/Net/HeatKernel.lean`. The constants depend only on `η`.

## Main definitions

* `LGT.heatDecay`: the number `2 (1 - η) / π²`.

## Main results

* `LGT.IsQuadraticBand.heat_lower`, `LGT.IsQuadraticBand.heat_estimate`.
-/

open Finset Real Filter Matrix

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ}

/-- In the Brillouin zone `∑_μ (2 - 2 cos k_μ) ≥ (4/π²) |k|²`. -/
theorem laplaceWave_ge_momentumSq {k : Fin D → ℝ} (hk : k ∈ brillouinZone D) :
    4 / π ^ 2 * momentumSq k ≤ laplaceWave k := by
  rw [momentumSq, mul_sum]
  exact sum_le_sum fun i _ ↦ wave_ge_sq ((mem_brillouinZone_iff.mp hk) i)

/-- `∑_μ (2 - 2 cos k_μ) ≤ |k|²`. -/
theorem laplaceWave_le_momentumSq (k : Fin D → ℝ) : laplaceWave k ≤ momentumSq k :=
  sum_le_sum fun i _ ↦ wave_le_sq (k i)

/-- `|k|² - ∑_μ (2 - 2 cos k_μ) ≤ |k|⁴`. -/
theorem momentumSq_sub_le (k : Fin D → ℝ) :
    momentumSq k - laplaceWave k ≤ momentumSq k ^ 2 := by
  rw [momentumSq, laplaceWave, ← sum_sub_distrib]
  refine (sum_le_sum (fun i _ ↦ sq_sub_wave_le (k i))).trans ?_
  simp_rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ sq_nonneg _

/-- The fourth-order term in the upper bound of a quadratic band satisfies `2 wavePenalty k ≤ |k|⁴`.
-/
theorem two_wavePenalty_le (hd : 2 ≤ D) (k : Fin D → ℝ) :
    2 * wavePenalty k ≤ momentumSq k ^ 2 := by
  have hD : 2 ≤ (D : ℝ) := by exact_mod_cast hd
  have h := (le_div_iff₀ (show 0 < 2 * (D : ℝ) by linarith)).mp
    (wavePenalty_quadratic (by omega) k)
  have h₂ := pow_le_pow_left₀ (laplaceWave_nonneg k) (laplaceWave_le_momentumSq k) 2
  nlinarith [wavePenalty_nonneg k]

/-- The number `2 (1 - η) / π²`; twice this number is the constant in the quadratic lower bound of
the level in units of `w (2 - 2/D)`. -/
def heatDecay (η : ℝ) := 2 * (1 - η) / π ^ 2

namespace IsQuadraticBand

variable {I : Type*} [Fintype I] [DecidableEq I]
  {M : (Fin D → ℂ) → Matrix I I ℂ} {E : (Fin D → ℝ) → ℝ} {w η : ℝ}
  (h : IsQuadraticBand M E w η)

include h

theorem decay_pos : 0 < heatDecay η := by
  have hs := sub_pos.mpr h.small
  unfold heatDecay
  positivity

theorem decay_le : 2 * heatDecay η ≤ 1 := by
  rw [heatDecay, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three, h.nonneg]

/-- In the Brillouin zone the level is at least `E(0) + (4 (1 - η) / π²) w (2 - 2/D) |k|²`. -/
theorem heat_lower {k : Fin D → ℝ} (hk : k ∈ brillouinZone D) :
    2 * heatDecay η * (w * waveSlope D) * momentumSq k ≤ E k - E 0 := by
  have hc := sub_pos.mpr h.small
  have hw := h.pos
  have hl := zero_lt_one.trans_le (waveSlope_ge h.dim)
  have hq := mul_le_mul_of_nonneg_left (laplaceWave_ge_momentumSq hk)
    (show 0 ≤ (1 - η) * (w * waveSlope D) by positivity)
  refine le_trans ?_ (h.lower k)
  rw [heatDecay]
  convert hq using 1 <;> ring

/-- **The estimates for the heat kernel.** A continuous level with a quadratic band edge satisfies
`HasHeatEstimate` with the coefficient `w (2 - 2/D)`, the decay constant `2 (1 - η) / π²`, the
relative error `η` and the constant `1` for the quartic term. -/
theorem heat_estimate (he : Continuous E) :
    HasHeatEstimate E (w * waveSlope D) (heatDecay η) η 1 := by
  have hl := waveSlope_ge h.dim
  have hw := h.pos
  have hc := sub_pos.mpr h.small
  have hη := h.nonneg
  have hs := zero_lt_one.trans_le hl
  refine ⟨he, mul_pos hw hs, h.decay_pos, h.decay_le, hη, zero_le_one,
    fun _ hk ↦ h.heat_lower hk, fun k _ ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have hq := momentumSq_sub_le k
    linarith [h.lower k, mul_le_mul_of_nonneg_left (show
      momentumSq k - laplaceWave k ≤ η * momentumSq k + momentumSq k ^ 2 - η * laplaceWave k by
        linarith [mul_le_mul_of_nonneg_left (laplaceWave_le_momentumSq k) hη])
        (show 0 ≤ w * waveSlope D by positivity)]
  · have hp : (1 + η) * wavePenalty k ≤ waveSlope D * momentumSq k ^ 2 := by
      nlinarith [wavePenalty_nonneg k, two_wavePenalty_le h.dim k,
        mul_le_mul_of_nonneg_right hl (sq_nonneg (momentumSq k))]
    linarith [h.upper k, mul_le_mul_of_nonneg_left hp hw.le,
      mul_le_mul_of_nonneg_left (laplaceWave_le_momentumSq k)
        (show 0 ≤ (1 + η) * (w * waveSlope D) by positivity)]

end IsQuadraticBand

end LGT

end

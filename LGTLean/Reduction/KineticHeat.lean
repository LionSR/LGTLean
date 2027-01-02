/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.KineticMass
import LGTLean.Reduction.QuadraticHeat

/-!
# Gaussian limit of the heat kernel with the exact kinetic coefficient

Let `E : ℝ^D → ℝ` be the continuous lowest level of a Bloch matrix, with a quadratic minimum at
zero: `E(k) - E(0) = b |k|² + O(|k|⁴)` (`HasKineticCoefficient E b`,
`LGTLean/Reduction/KineticMass.lean`), and `E(k) - E(0)` bounded below by a multiple of
`∑_μ (2 - 2 cos k_μ)` (part of `IsQuadraticBand M E w η`, `LGTLean/Reduction/QuadraticBand.lean`).
If also `|b - w (2 - 2/D)| ≤ η w (2 - 2/D)`, this file proves that for a constant `K`, all `t > 0`
and all `x`

    |(4π b t)^{D/2} p_t(x) - e^{-|x|² / (4 b t)}| ≤ K / t,

with `p_t(x)` the Fourier integral of `e^{-t (E(k) - E(0))}` over the Brillouin zone
(`HasGaussianLimit E b K`). Away from zero only the continuity of `E` and the lower bound are used,
so levels may cross there.

## Main results

* `LGT.HasKineticCoefficient.global`: the quartic remainder on the whole Brillouin zone.
* `LGT.IsQuadraticBand.gaussian`: the Gaussian limit.
-/

open Finset Real Filter Matrix

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ}

variable {I : Type*} [Fintype I] [DecidableEq I]
  {M : (Fin D → ℂ) → Matrix I I ℂ} {E : (Fin D → ℝ) → ℝ} {b w η : ℝ}

/-- If `E` is continuous and has the kinetic coefficient `b` at zero, then
`|E(k) - E(0) - b |k|²| ≤ b A |k|⁴` on the whole Brillouin zone, with a constant `A` that depends on
`E`. Near zero this is the Taylor expansion, and elsewhere it follows from compactness. -/
theorem HasKineticCoefficient.global (h : HasKineticCoefficient E b) (he : Continuous E) :
    ∃ A, 0 ≤ A ∧ ∀ k ∈ brillouinZone D,
      |E k - E 0 - b * momentumSq k| ≤ b * (A * momentumSq k ^ 2) := by
  obtain ⟨C, hC, hr⟩ := h.expansion
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hr
  have hb := h.pos
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Fin D → ℝ) π).exists_bound_of_continuousOn
    (f := fun k ↦ E k - E 0 - b * momentumSq k) (by fun_prop)
  let A := max C (|L| / δ ^ 4)
  refine ⟨A / b, by unfold A; positivity, ?_⟩
  intro k hk
  rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']
  have ha : 0 ≤ A := hC.le.trans (le_max_left _ _)
  have hq : ‖k‖ ^ 4 ≤ momentumSq k ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (norm_sq_le_momentumSq k) 2
  rcases lt_or_ge ‖k‖ δ with hk' | hk'
  · exact (hd (y := k) (by rwa [dist_zero_right])).trans
      (mul_le_mul (le_max_left _ _) hq (by positivity) ha)
  · have hl := hL k hk
    rw [Real.norm_eq_abs] at hl
    refine (hl.trans (le_abs_self _)).trans ?_
    have hm : |L| / δ ^ 4 ≤ A := le_max_right _ _
    exact ((div_le_iff₀ (by positivity)).mp hm).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hδ.le hk' 4).trans hq) ha)

/-- **Gaussian limit of the heat kernel.** For a continuous level `E` with a quadratic band edge,
with the kinetic coefficient `b` and `|b - w (2 - 2/D)| ≤ η w (2 - 2/D)`, the rescaled heat kernel
differs from `e^{-|x|²/(4bt)}` by at most `K / t`, uniformly in `x`, for some constant `K`. -/
theorem IsQuadraticBand.gaussian (h : IsQuadraticBand M E w η) (he : Continuous E)
    (hb : HasKineticCoefficient E b)
    (ha : |b - w * waveSlope D| ≤ η * (w * waveSlope D)) :
    ∃ K, HasGaussianLimit E b K := by
  obtain ⟨A, hA, hk⟩ := hb.global he
  let c := heatDecay η / (1 + η)
  have hη := h.nonneg
  have hc := h.decay_pos
  have hcc : 2 * c ≤ 1 := by
    rw [show c = _ from rfl, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [h.decay_le]
  have he' : HasHeatEstimate E b c 0 A := by
    refine ⟨he, hb.pos, by unfold c; positivity, hcc, le_rfl, hA, ?_, ?_⟩
    · intro k h₁
      refine le_trans ?_ (h.heat_lower h₁)
      have hm : b / (1 + η) ≤ w * waveSlope D :=
        (div_le_iff₀ (by positivity)).mpr (by linarith [(abs_le.mp ha).2])
      unfold c
      convert mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * heatDecay η))
        (momentumSq_nonneg k) using 1
      ring
    · simpa using hk
  exact he'.gaussian_limit

end LGT

end

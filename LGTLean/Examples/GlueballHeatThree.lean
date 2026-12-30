/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballQuadraticThree
import LGTLean.Reduction.KineticHeat

/-!
# Two quantitative Gaussian limits for the lowest SU(3) dispersion

At fixed coupling, use the exact kinetic coefficient and obtain a
uniform inverse-time error. With only the explicit second-order
coefficient the estimate is uniform also in the coupling, at the
cost of the relative spectral error. This is the scalar kernel of
the lowest glueball energy, with the mass subtracted. No identification
with a specific local plaquette two-point function is asserted.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β g δ η : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
  {E : (Fin D → ℝ) → ℝ}

namespace IsGlueballEdgeThree

variable (h : IsGlueballEdgeThree a β g δ η σ M E)

include h

/-- **Gaussian propagation with the physical kinetic coefficient**.
`HasGaussianLimit.origin` gives the exact leading return amplitude and
`.diffusive` controls arbitrary rescaled displacements. -/
theorem heat :
    ∃ b K, HasKineticCoefficient E b ∧
      |b - weightThree a β * waveSlope D| ≤ η * (weightThree a β * waveSlope D) ∧
      HasGaussianLimit E b K := by
  obtain ⟨b,hb,ha⟩ := h.kinetic
  obtain ⟨K,hK⟩ := h.dispersion.gaussian h.continuous hb ha
  exact ⟨b,K,hb,ha,hK⟩

private theorem heat_six :
    HasHeatEstimate E (weightThree a β * waveSlope D) (1 / 6) η 1 := by
  have he := h.dispersion.heat_estimate h.continuous
  have ha : 1 / 6 ≤ heatDecay η := by
    rw [heatDecay, le_div_iff₀ (by positivity)]
    nlinarith [h.small, Real.pi_lt_d2, Real.pi_pos]
  refine { he with decay := by norm_num, small := by norm_num, lower := ?_ }
  intro k hk
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) he.pos.le)
    (momentumSq_nonneg _)) (he.lower k hk)

/-- **Joint weak-coupling and long-time estimate**, entirely explicit
in `η`, dimension and dimensionless time `r = b₀ t`. One may send
`η → 0` and `r → ∞` at unrelated rates. -/
theorem heat_uniform {t : ℝ} (ht : 0 < t) (x : Fin D → ℝ) :
    let r := weightThree a β * waveSlope D * t
    ‖(heatScale D r : ℂ) * bandHeatKernel E t x -
      (Real.exp (-momentumSq x / (4 * r)) : ℂ)‖ ≤
      (6 * η + 150 / r) * (6 : ℝ) ^ ((D : ℝ) / 2) := by
  refine (h.heat_six.kernel ht x).trans_eq ?_
  rw [heatError, Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
    div_div_eq_mul_div, div_one]
  ring

end IsGlueballEdgeThree

end LGT.YangMills

end

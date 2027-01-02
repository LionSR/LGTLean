/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundFlow

/-!
# Correlations of a unitary flow at two times

For a one-parameter unitary group `W` and vectors `x`, `y`, the correlation at the times `s` and `r`
is `⟪W_s x, W_r y⟫`. Replacing `W_t` by `e^{ict} W_t` (`W.rotate c`), which shifts the origin of
energy, multiplies all correlations at the same two times by the same phase `e^{ic(r - s)}`. An
equality of two such correlations does not depend on the origin of energy.

## Main definitions

* `ManyBody.UnitaryFlow.timeCorrelation`: the correlation.

## Main results

* `ManyBody.UnitaryFlow.timeCorrelation_eq_of_rotate`: independence of the origin of energy.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody.UnitaryFlow

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- The correlation `⟪W_s x, W_r y⟫` of the vectors `x` and `y` at the times `s` and `r`. -/
def timeCorrelation (W : UnitaryFlow B) (s r : ℝ) (x y : B) : ℂ := ⟪W s x, W r y⟫_ℂ

theorem timeCorrelation_eq (W : UnitaryFlow B) (s r : ℝ) (x y : B) :
    W.timeCorrelation s r x y = ⟪W s x, W r y⟫_ℂ := rfl

/-- If the correlations at the times `s` and `r` of the pairs `(a, b)` and `(d, e)` are equal for
the flow `e^{ict} W_t`, then they are equal for `W_t`. -/
theorem timeCorrelation_eq_of_rotate {W : UnitaryFlow B} {c s r : ℝ} {a b d e : B}
    (h : (W.rotate c).timeCorrelation s r a b = (W.rotate c).timeCorrelation s r d e) :
    W.timeCorrelation s r a b = W.timeCorrelation s r d e := by
  simp only [timeCorrelation, rotate_apply, inner_smul_left, inner_smul_right] at h
  have h₁ := Complex.exp_ne_zero (↑(c * s) * Complex.I)
  have h₂ := Complex.exp_ne_zero (↑(c * r) * Complex.I)
  exact mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr h₁) (mul_left_cancel₀ h₂ h)

end ManyBody.UnitaryFlow

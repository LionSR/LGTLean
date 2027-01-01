/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundFlow

/-!
# Two-time correlations

A shift of the energy origin multiplies all two-time correlations by the
same phase. In particular equality of two such correlations is independent
of that choice.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody.UnitaryFlow

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- The two-time matrix element between vectors `x` and `y`. -/
def timeCorrelation (W : UnitaryFlow B) (s r : ℝ) (x y : B) : ℂ := ⟪W s x, W r y⟫_ℂ

theorem timeCorrelation_eq (W : UnitaryFlow B) (s r : ℝ) (x y : B) :
    W.timeCorrelation s r x y = ⟪W s x, W r y⟫_ℂ := rfl

/-- Cancel the common phase in a comparison of two correlations. -/
theorem timeCorrelation_eq_of_rotate {W : UnitaryFlow B} {c s r : ℝ} {a b d e : B}
    (h : (W.rotate c).timeCorrelation s r a b = (W.rotate c).timeCorrelation s r d e) :
    W.timeCorrelation s r a b = W.timeCorrelation s r d e := by
  simp only [timeCorrelation, rotate_apply, inner_smul_left, inner_smul_right] at h
  have h₁ := Complex.exp_ne_zero (↑(c * s) * Complex.I)
  have h₂ := Complex.exp_ne_zero (↑(c * r) * Complex.I)
  exact mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr h₁) (mul_left_cancel₀ h₂ h)

end ManyBody.UnitaryFlow

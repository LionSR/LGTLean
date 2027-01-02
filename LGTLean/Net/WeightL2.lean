/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AverageGain
import LGTLean.Net.ExcitedDensities
import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplication by a weight on `L²`

Let `π` be a measure and `w` a measurable function with values in `[0, 1]`
(`LGT.FluxTail.IsWeight`). The multiplication by `w` is a self-adjoint operator on `L²(π)` of norm
at most one, `LGT.FluxTail.weightL2`. For the indicator of a measurable set `S` it is the projection
on the functions that vanish outside of `S` (`LGT.FluxTail.weightL2_indicator`).

The operator is defined for every function, and is zero if the function is not a weight.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT.FluxTail

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **A weight**: a measurable function with values in `[0, 1]`. -/
structure IsWeight (w : X → ℝ) : Prop where
  measurable : Measurable w
  nonneg : ∀ x, 0 ≤ w x
  le_one : ∀ x, w x ≤ 1

theorem IsWeight.comp {w : X → ℝ} (hw : IsWeight w) {f : Y → X} (hf : Measurable f) :
    IsWeight fun y ↦ w (f y) :=
  ⟨hw.measurable.comp hf, fun _ ↦ hw.nonneg _, fun _ ↦ hw.le_one _⟩

theorem isWeight_indicator {S : Set X} (hS : MeasurableSet S) :
    IsWeight (S.indicator fun _ ↦ (1 : ℝ)) where
  measurable := measurable_const.indicator hS
  nonneg := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  le_one x := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x

theorem IsWeight.memLp {w : X → ℝ} (hw : IsWeight w) (π : Measure X) :
    MemLp (fun x ↦ (w x : ℂ)) ∞ π :=
  memLp_top_of_bound (Complex.measurable_ofReal.comp hw.measurable).aestronglyMeasurable 1
    (.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw.nonneg x)]
      exact hw.le_one x)

variable (π : Measure X)

open scoped Classical in
/-- **The multiplication by a weight**, `f ↦ w f`. -/
def weightL2 (w : X → ℝ) : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  if h : IsWeight w then
    (ContinuousLinearMap.mul ℂ ℂ).holderL π ∞ 2 2 ((h.memLp π).toLp _) else 0

variable {π} {w : X → ℝ}

theorem coeFn_weightL2 (hw : IsWeight w) (f : Lp ℂ 2 π) :
    weightL2 π w f =ᵐ[π] fun x ↦ (w x : ℂ) * f x := by
  rw [weightL2, dite_eq_left hw]
  refine (ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ) _ f).trans ?_
  filter_upwards [(hw.memLp π).coeFn_toLp] with x hx
  rw [hx]
  rfl

/-- **The expectation of a weight.** -/
theorem inner_weightL2 (hw : IsWeight w) (f : Lp ℂ 2 π) :
    ⟪f, weightL2 π w f⟫_ℂ = ((∫ x, w x * ‖f x‖ ^ 2 ∂π : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weightL2 hw f] with x hx
  rw [hx, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem isSymmetric_weightL2 (w : X → ℝ) :
    (weightL2 π w : Lp ℂ 2 π →ₗ[ℂ] Lp ℂ 2 π).IsSymmetric := fun f g ↦ by
  change ⟪weightL2 π w f, g⟫_ℂ = ⟪f, weightL2 π w g⟫_ℂ
  by_cases hw : IsWeight w
  · rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weightL2 hw f, coeFn_weightL2 hw g] with x h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  · rw [weightL2, dite_eq_right hw]
    simp

theorem isSelfAdjoint_weightL2 (w : X → ℝ) : IsSelfAdjoint (weightL2 π w) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_weightL2 w)

theorem norm_weightL2_apply_le (w : X → ℝ) (f : Lp ℂ 2 π) : ‖weightL2 π w f‖ ≤ ‖f‖ := by
  by_cases hw : IsWeight w
  · refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_weightL2 hw f] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw.nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw.le_one x)
  · rw [weightL2, dite_eq_right hw]
    simp

theorem norm_weightL2_le (w : X → ℝ) : ‖weightL2 π w‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_weightL2_apply_le w f).trans_eq (one_mul _).symm

/-- **The indicator of a set** gives the projection. -/
theorem weightL2_indicator {S : Set X} (hS : MeasurableSet S) :
    weightL2 π (S.indicator fun _ ↦ 1) = (supportedL2 π S).starProjection := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ((coeFn_weightL2 (isWeight_indicator hS) f).trans
    (.trans (.of_forall fun x ↦ ?_) (coeFn_starProjection_supportedL2 hS f).symm))
  by_cases hx : x ∈ S <;> simp [hx]

/-- **The energy of a weight**: `∫ (1 - w) |f|²`. -/
def weightEnergy (π : Measure X) (w : X → ℝ) (f : Lp ℂ 2 π) : ℝ :=
  ‖f‖ ^ 2 - (⟪f, weightL2 π w f⟫_ℂ).re

theorem weightEnergy_nonneg (w : X → ℝ) (f : Lp ℂ 2 π) : 0 ≤ weightEnergy π w f := by
  have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) f (weightL2 π w f))
  have h2 := mul_le_mul_of_nonneg_left (norm_weightL2_apply_le w f) (norm_nonneg f)
  rw [weightEnergy, sq]
  exact sub_nonneg.2 (h1.trans h2)

theorem weightEnergy_le (w : X → ℝ) (f : Lp ℂ 2 π) : weightEnergy π w f ≤ ‖f‖ ^ 2 := by
  refine sub_le_self _ ?_
  by_cases hw : IsWeight w
  · rw [inner_weightL2 hw, Complex.ofReal_re]
    exact integral_nonneg fun x ↦ mul_nonneg (hw.nonneg x) (sq_nonneg _)
  · rw [weightL2, dite_eq_right hw]
    simp

/-- The energy of a weight as an integral. -/
theorem weightEnergy_eq_integral (hw : IsWeight w) (f : Lp ℂ 2 π) :
    weightEnergy π w f = ∫ x, (1 - w x) * ‖f x‖ ^ 2 ∂π := by
  have h1 : Integrable (fun x ↦ ‖f x‖ ^ 2) π := (Lp.memLp f).integrable_norm_pow (by norm_num)
  have h2 : Integrable (fun x ↦ w x * ‖f x‖ ^ 2) π :=
    h1.bdd_mul hw.measurable.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hw.nonneg x)]
      exact hw.le_one x)
  have h3 : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂π := by
    have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
    rw [L2.inner_def] at h4
    have h5 : ∫ x, ⟪f x, f x⟫_ℂ ∂π = ((∫ x, ‖f x‖ ^ 2 ∂π : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change ⟪f x, f x⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h5] at h4
    refine Complex.ofReal_injective (Eq.trans ?_ h4.symm)
    rw [Complex.ofReal_pow]
    rfl
  rw [weightEnergy, inner_weightL2 hw, Complex.ofReal_re, h3, ← integral_sub h1 h2]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- The energy of an indicator. -/
theorem weightEnergy_indicator {S : Set X} (hS : MeasurableSet S) (f : Lp ℂ 2 π) :
    weightEnergy π (S.indicator fun _ ↦ 1) f = ‖f - (supportedL2 π S).starProjection f‖ ^ 2 := by
  have h1 := sq_norm_sub_projection (supportedL2 π S) f
  have h2 : ⟪f, (supportedL2 π S).starProjection f⟫_ℂ =
      ((‖(supportedL2 π S).starProjection f‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← (supportedL2 π S).starProjection_eq_self_iff.2
      ((supportedL2 π S).starProjection_apply_mem f)]
    rw [← Submodule.inner_starProjection_left_eq_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [weightEnergy, weightL2_indicator hS, h1, h2, Complex.ofReal_re]

end LGT.FluxTail

end

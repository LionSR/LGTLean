/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Averages over shifts do not raise quadratic integrals

On a commutative group with an invariant probability measure, the average of a function over a law
of shifts has a weighted square integral at most that of the function, up to the variation of the
weight under the shifts (`LGT.Digitization.integral_mul_sq_average_le`). This is Jensen's inequality
followed by an exchange of integrals. The statement mentions no gauge theory; it is kept here while
its only use is `LGTLean/Models/Digitization/`.
-/

open MeasureTheory

namespace LGT.Digitization

/-- Jensen's inequality for the square. -/
theorem sq_integral_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    (∫ x, g x ∂Q) ^ 2 ≤ ∫ x, g x ^ 2 ∂Q := by
  have h1 : Integrable g Q := Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)
  have h2 : Integrable (fun x ↦ g x ^ 2) Q :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2)
  exact ConvexOn.map_integral_le (s := Set.univ) (μ := Q) (f := g) (g := fun t : ℝ ↦ t ^ 2)
    even_two.convexOn_pow (continuous_pow 2).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) h1 h2

variable {T : Type*} [AddCommGroup T] [MeasurableSpace T] [MeasurableAdd₂ T]
  {μ : Measure T} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- **An average over shifts does not raise a weighted square integral**, up to the variation of
the weight. -/
theorem integral_mul_sq_average_le (Q : Measure T) [IsProbabilityMeasure Q] {H : T → ℝ}
    (hH : Measurable H) {C : ℝ} (hC : ∀ y, |H y| ≤ C) {w w' : T → ℝ} (hw : Measurable w)
    (hw' : Measurable w') {W : ℝ} (hw0 : ∀ y, 0 ≤ w y) (hwW : ∀ y, w y ≤ W)
    (hwW' : ∀ y, |w' y| ≤ W) (h : ∀ᵐ σ ∂Q, ∀ y, w y ≤ w' (y + σ)) :
    ∫ y, w y * (∫ σ, H (y + σ) ∂Q) ^ 2 ∂μ ≤ ∫ y, w' y * H y ^ 2 ∂μ := by
  have hadd : Measurable fun p : T × T ↦ p.1 + p.2 := measurable_add
  let K : T → ℝ := fun y ↦ w' y * H y ^ 2
  have hK : Measurable K := hw'.mul (hH.pow_const 2)
  have hW : 0 ≤ W := (hw0 0).trans (hwW 0)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hH2 : ∀ y, H y ^ 2 ≤ C ^ 2 := fun y ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2
  have hKb : ∀ y, ‖K y‖ ≤ W * C ^ 2 := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (H y))]
    exact mul_le_mul (hwW' y) (hH2 y) (sq_nonneg _) hW
  have hKi : Integrable (fun p : T × T ↦ K (p.1 + p.2)) (μ.prod Q) :=
    Integrable.of_bound (hK.comp hadd).aestronglyMeasurable (W * C ^ 2)
      (Filter.Eventually.of_forall fun p ↦ hKb _)
  have hAm : Measurable fun y ↦ ∫ σ, H (y + σ) ∂Q :=
    ((hH.comp hadd).stronglyMeasurable.integral_prod_right' (ν := Q)).measurable
  have hAb : ∀ y, |∫ σ, H (y + σ) ∂Q| ≤ C := fun y ↦ by
    have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun σ ↦ H (y + σ))
      (Filter.Eventually.of_forall fun σ ↦ hC _)
    simpa using this
  have hs : ∀ y, w y * (∫ σ, H (y + σ) ∂Q) ^ 2 ≤ ∫ σ, K (y + σ) ∂Q := fun y ↦ by
    have hm : Measurable fun σ ↦ H (y + σ) := hH.comp (measurable_const_add y)
    calc _ ≤ w y * ∫ σ, H (y + σ) ^ 2 ∂Q :=
          mul_le_mul_of_nonneg_left (sq_integral_le Q hm fun σ ↦ hC _) (hw0 y)
      _ = ∫ σ, w y * H (y + σ) ^ 2 ∂Q := (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono_ae
          (Integrable.of_bound ((hm.pow_const 2).const_mul _).aestronglyMeasurable (W * C ^ 2)
            (Filter.Eventually.of_forall fun σ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 y) (sq_nonneg _))]
              exact mul_le_mul (hwW y) (hH2 _) (sq_nonneg _) hW))
          (Integrable.of_bound (hK.comp (measurable_const_add y)).aestronglyMeasurable _
            (Filter.Eventually.of_forall fun σ ↦ hKb _))
          (by filter_upwards [h] with σ hσ
              exact mul_le_mul_of_nonneg_right (hσ y) (sq_nonneg _))
  calc _ ≤ ∫ y, ∫ σ, K (y + σ) ∂Q ∂μ := by
        refine integral_mono ?_ hKi.integral_prod_left hs
        refine Integrable.of_bound (hw.mul (hAm.pow_const 2)).aestronglyMeasurable (W * C ^ 2)
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 y) (sq_nonneg _))]
        refine mul_le_mul (hwW y) ?_ (sq_nonneg _) hW
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hAb y) 2
    _ = ∫ σ, ∫ y, K (y + σ) ∂μ ∂Q := integral_integral_swap hKi
    _ = ∫ _σ, ∫ y, K y ∂μ ∂Q := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
        have := integral_add_left_eq_self (μ := μ) K σ
        simpa only [add_comm σ] using this
    _ = _ := by simp [K]

/-- An average over shifts does not raise the square integral. -/
theorem integral_sq_average_le (Q : Measure T) [IsProbabilityMeasure Q] {H : T → ℝ}
    (hH : Measurable H) {C : ℝ} (hC : ∀ y, |H y| ≤ C) :
    ∫ y, (∫ σ, H (y + σ) ∂Q) ^ 2 ∂μ ≤ ∫ y, H y ^ 2 ∂μ := by
  have := integral_mul_sq_average_le (μ := μ) Q hH hC (w := fun _ ↦ 1) (w' := fun _ ↦ 1) (W := 1)
    measurable_const measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ ↦ by simp)
    (Filter.Eventually.of_forall fun _ _ ↦ le_rfl)
  simpa only [one_mul] using this

end LGT.Digitization

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AverageGain
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The energy of transformations that are chosen with a density

Let the transformations `act k` of a probability space `X` preserve the measure, and let `ν ≥ 0` be
a function of `k` with the integral one. For `f ∈ L²(X)` the energy

`‖f‖² - ∫ dk ν(k) Re ⟨f, f ∘ act k⟩` (`LGT.densityForm`)

is the mean of `1 - ν*`, `ν*` the average of the transformations with the weight `ν`. The integral
converges (`LGT.integrable_densityForm`).

* `LGT.le_densityForm`: it is at least `‖f‖²` minus the mean product of `|f|` with its transforms
  (`LGT.densityAverageGain`), and so at least zero (`LGT.densityForm_nonneg`);
* `LGT.densityForm_eq`: for a function with values in `[0, ∞)` the first bound is an equality.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT

variable {K X : Type*} [MeasurableSpace K] [MeasurableSpace X] {π : Measure X} {μ : Measure K}
  {act : K → X → X} {ν : K → ℝ≥0∞}

/-- **The mean product** of a function and its transforms, with the weight `ν`. -/
def densityAverageGain (π : Measure X) (μ : Measure K) (ν : K → ℝ≥0∞) (act : K → X → X)
    (F : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ k, ν k * ∫⁻ x, F x * F (act k x) ∂π ∂μ

theorem densityAverageGain_congr [SFinite π] (hact : ∀ k, MeasurePreserving (act k) π π)
    {F F' : X → ℝ≥0∞} (h : F =ᵐ[π] F') :
    densityAverageGain π μ ν act F = densityAverageGain π μ ν act F' := by
  refine lintegral_congr fun k ↦ congrArg (ν k * ·) (lintegral_congr_ae ?_)
  filter_upwards [h, (hact k).quasiMeasurePreserving.ae h] with x h1 h2
  rw [h1, h2]

omit [MeasurableSpace K] in
/-- One transformation. -/
theorem lintegral_mul_act_le (hact : ∀ k, MeasurePreserving (act k) π π) {F : X → ℝ≥0∞}
    (hF : Measurable F) (k : K) : ∫⁻ x, F x * F (act k x) ∂π ≤ ∫⁻ x, F x ^ 2 ∂π := by
  refine (lintegral_mul_le_sqrt hF.aemeasurable
    (hF.comp (hact k).measurable).aemeasurable).trans (le_of_eq ?_)
  have h1 := (hact k).lintegral_comp (hF.pow_const 2)
  simp only [Function.comp_apply]
  rw [h1, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

/-- The gain is at most the norm. -/
theorem densityAverageGain_le (hact : ∀ k, MeasurePreserving (act k) π π)
    (hν : ∫⁻ k, ν k ∂μ = 1) (hνm : Measurable ν) {F : X → ℝ≥0∞} (hF : Measurable F) :
    densityAverageGain π μ ν act F ≤ ∫⁻ x, F x ^ 2 ∂π := by
  refine (lintegral_mono fun k ↦ mul_le_mul_right (lintegral_mul_act_le hact hF k) _).trans ?_
  rw [lintegral_mul_const _ hνm, hν, one_mul]

/-- **The energy** `‖f‖² - ∫ dk ν(k) Re ⟨f, f ∘ act k⟩`. -/
def densityForm (μ : Measure K) (ν : K → ℝ≥0∞) (hact : ∀ k, MeasurePreserving (act k) π π)
    (f : Lp ℂ 2 π) : ℝ :=
  ‖f‖ ^ 2 - ∫ k, (ν k).toReal * (⟪f, Lp.compMeasurePreserving (act k) (hact k) f⟫_ℂ).re ∂μ

section Form

variable (hact : ∀ k, MeasurePreserving (act k) π π) (hm : Measurable fun p : K × X ↦ act p.1 p.2)

omit [MeasurableSpace K] in
theorem inner_act_eq (f : Lp ℂ 2 π) {g : X → ℂ} (hg : f =ᵐ[π] g) (k : K) :
    ⟪f, Lp.compMeasurePreserving (act k) (hact k) f⟫_ℂ =
      ∫ x, (starRingEnd ℂ) (g x) * g (act k x) ∂π := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg, Lp.coeFn_compMeasurePreserving f (hact k),
    (hact k).quasiMeasurePreserving.ae hg] with x h1 h2 h3
  rw [h2, Function.comp_apply, h1, h3, RCLike.inner_apply, mul_comm]

include hact hm in
/-- **The integral converges.** -/
theorem integrable_densityForm [SFinite π] [SFinite μ] (hν : ∫⁻ k, ν k ∂μ = 1)
    (hνm : Measurable ν) (f : Lp ℂ 2 π) : Integrable (fun k ↦ (ν k).toReal *
      (⟪f, Lp.compMeasurePreserving (act k) (hact k) f⟫_ℂ).re) μ := by
  have hf := Lp.aestronglyMeasurable f
  set g := hf.mk f with hg
  have hgm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have h1 : Integrable (fun k ↦ (ν k).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hνm.aemeasurable (by rw [hν]; exact ENNReal.one_ne_top)
  have h2 : StronglyMeasurable fun k ↦ ∫ x, (starRingEnd ℂ) (g x) * g (act k x) ∂π := by
    refine StronglyMeasurable.integral_prod_right' (f := fun p : K × X ↦
      (starRingEnd ℂ) (g p.2) * g (act p.1 p.2)) ?_
    exact ((Complex.continuous_conj.comp_stronglyMeasurable hgm).comp_measurable
      measurable_snd).mul (hgm.comp_measurable hm)
  have h3 : (fun k ↦ (⟪f, Lp.compMeasurePreserving (act k) (hact k) f⟫_ℂ).re) =
      fun k ↦ (∫ x, (starRingEnd ℂ) (g x) * g (act k x) ∂π).re :=
    funext fun k ↦ by rw [inner_act_eq hact f hf.ae_eq_mk k]
  refine h1.mul_bdd (c := ‖f‖ * ‖f‖) ?_ (.of_forall fun k ↦ ?_)
  · rw [h3]
    exact (Complex.continuous_re.comp_stronglyMeasurable h2).aestronglyMeasurable
  · refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
    rw [Lp.norm_compMeasurePreserving]

/-- One transformation, for the absolute value. -/
theorem re_inner_act_le (f : Lp ℂ 2 π) {F : X → ℝ≥0∞} (hF : Measurable F)
    (hFe : (fun x ↦ ‖f x‖ₑ) =ᵐ[π] F) (hN : ∫⁻ x, F x ^ 2 ∂π ≠ ∞) (k : K) :
    (⟪f, Lp.compMeasurePreserving (act k) (hact k) f⟫_ℂ).re ≤
      (∫⁻ x, F x * F (act k x) ∂π).toReal := by
  have hfin := ne_top_of_le_ne_top hN (lintegral_mul_act_le hact hF k)
  refine (Complex.re_le_norm _).trans ?_
  rw [← toReal_eNorm]
  refine ENNReal.toReal_mono hfin ?_
  rw [inner_act_eq hact f (Filter.EventuallyEq.refl _ _) k]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr_ae ?_))
  filter_upwards [hFe, (hact k).quasiMeasurePreserving.ae hFe] with x h1 h2
  rw [eNorm_mul, ← h1, ← h2, ← ofReal_norm (starRingEnd ℂ (f x)), RCLike.norm_conj, ofReal_norm]

include hact hm in
theorem toReal_densityAverageGain [SFinite π] (hν : ∫⁻ k, ν k ∂μ = 1) (hνm : Measurable ν)
    {F : X → ℝ≥0∞} (hF : Measurable F) (hN : ∫⁻ x, F x ^ 2 ∂π ≠ ∞) :
    Integrable (fun k ↦ (ν k).toReal * (∫⁻ x, F x * F (act k x) ∂π).toReal) μ ∧
    ∫ k, (ν k).toReal * (∫⁻ x, F x * F (act k x) ∂π).toReal ∂μ =
      (densityAverageGain π μ ν act F).toReal := by
  have h1 : Measurable fun k ↦ ν k * ∫⁻ x, F x * F (act k x) ∂π :=
    hνm.mul ((hF.comp measurable_snd).mul (hF.comp hm)).lintegral_prod_right'
  have h2 : ∫⁻ k, ν k * ∫⁻ x, F x * F (act k x) ∂π ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hN (densityAverageGain_le hact hν hνm hF)
  simp only [← ENNReal.toReal_mul]
  exact ⟨integrable_toReal_of_lintegral_ne_top h1.aemeasurable h2,
    integral_toReal h1.aemeasurable (ae_lt_top h1 h2)⟩

include hm in
/-- **The energy is at least that of the absolute value.** -/
theorem le_densityForm [SFinite π] [SFinite μ] (hν : ∫⁻ k, ν k ∂μ = 1) (hνm : Measurable ν)
    (f : Lp ℂ 2 π) {F : X → ℝ≥0∞} (hF : Measurable F) (hFe : (fun x ↦ ‖f x‖ₑ) =ᵐ[π] F)
    (hN : ∫⁻ x, F x ^ 2 ∂π ≠ ∞) :
    ‖f‖ ^ 2 - (densityAverageGain π μ ν act F).toReal ≤ densityForm μ ν hact f := by
  obtain ⟨h1, h2⟩ := toReal_densityAverageGain (μ := μ) hact hm hν hνm hF hN
  rw [densityForm, ← h2]
  refine sub_le_sub_left (integral_mono (integrable_densityForm hact hm hν hνm f) h1 fun k ↦ ?_) _
  exact mul_le_mul_of_nonneg_left (re_inner_act_le hact f hF hFe hN k) ENNReal.toReal_nonneg

include hm in
/-- **The energy of a function with values in `[0, ∞)`.** -/
theorem densityForm_eq [SFinite π] (hν : ∫⁻ k, ν k ∂μ = 1) (hνm : Measurable ν)
    {F : X → ℝ≥0∞} (hF : Measurable F) {f : Lp ℂ 2 π}
    (hf : ∀ᵐ x ∂π, f x = ((F x).toReal : ℂ)) (hN : ∫⁻ x, F x ^ 2 ∂π ≠ ∞) :
    densityForm μ ν hact f = ‖f‖ ^ 2 - (densityAverageGain π μ ν act F).toReal := by
  rw [densityForm, ← (toReal_densityAverageGain (μ := μ) hact hm hν hνm hF hN).2]
  congr 1
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only
  congr 1
  have h1 : Measurable fun x ↦ F x * F (act k x) := hF.mul (hF.comp (hact k).measurable)
  have h2 := ne_top_of_le_ne_top hN (lintegral_mul_act_le hact hF k)
  rw [inner_act_eq hact f hf k, ← integral_toReal h1.aemeasurable (ae_lt_top h1 h2)]
  have h3 : ∀ x, (starRingEnd ℂ) ((F x).toReal : ℂ) * ((F (act k x)).toReal : ℂ) =
      (((F x * F (act k x)).toReal : ℝ) : ℂ) := fun x ↦ by
    rw [Complex.conj_ofReal, ENNReal.toReal_mul, Complex.ofReal_mul]
  simp only [h3]
  rw [integral_complex_ofReal, Complex.ofReal_re]

include hm in
theorem densityForm_nonneg [SFinite π] [SFinite μ] (hν : ∫⁻ k, ν k ∂μ = 1) (hνm : Measurable ν)
    (f : Lp ℂ 2 π) : 0 ≤ densityForm μ ν hact f := by
  have hfm : AEMeasurable (fun x ↦ ‖f x‖ₑ) π := (Lp.aestronglyMeasurable f).eNorm
  have hun : ∫⁻ x, hfm.mk _ x ^ 2 ∂π = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [ofReal_sq_norm_L2]
    exact lintegral_congr_ae (hfm.ae_eq_mk.mono fun x h1 ↦ congrArg (· ^ 2) h1.symm)
  have hN : ∫⁻ x, hfm.mk _ x ^ 2 ∂π ≠ ∞ := hun ▸ ENNReal.ofReal_ne_top
  refine le_trans ?_ (le_densityForm hact hm hν hνm f hfm.measurable_mk hfm.ae_eq_mk hN)
  have h1 := ENNReal.toReal_mono hN
    (densityAverageGain_le (μ := μ) hact hν hνm hfm.measurable_mk)
  rw [hun, ENNReal.toReal_ofReal (sq_nonneg _)] at h1
  linarith

end Form

end LGT

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DensityForm
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The energy of an average with a density in a basis of eigenfunctions

Let the transformations `act k` of `X` preserve a finite measure and let `ν ≥ 0` have the integral
one. The average of the transformations with the weight `ν` has the sesquilinear form
`∫ dk ν(k) ⟨f ∘ act k, g⟩` (`LGT.averageInner`).

* `LGT.averageInner_eq_mul`: if `b` is a bounded function with `∫ dk ν(k) b(act⁻¹ k x) = c b(x)` for
  all `x`, then `∫ dk ν(k) ⟨f ∘ act k, b⟩ = c ⟨f, b⟩` for all `f ∈ L²`.
* `LGT.hasSum_densityForm`: **if the functions of a Hilbert basis `B` have this property with the
  numbers `c i`, then the energy `‖f‖² - ∫ dk ν(k) Re ⟨f, f ∘ act k⟩` of every `f ∈ L²` is
  `Σ_i (1 - c i) |⟨B i, f⟩|²`.**
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT

variable {K X : Type*} [MeasurableSpace K] [MeasurableSpace X] {π : Measure X} {μ : Measure K}
  {act : K → X → X} {ν : K → ℝ≥0∞}

/-- **The form of an average** with the weight `ν`. -/
def averageInner (μ : Measure K) (ν : K → ℝ≥0∞) (hact : ∀ k, MeasurePreserving (act k) π π)
    (f g : Lp ℂ 2 π) : ℂ :=
  ∫ k, ((ν k).toReal : ℂ) * ⟪Lp.compMeasurePreserving (act k) (hact k) f, g⟫_ℂ ∂μ

variable (hact : ∀ k, MeasurePreserving (act k) π π)

omit [MeasurableSpace K] in
theorem inner_comp_eq (f g : Lp ℂ 2 π) {F H : X → ℂ} (hF : f =ᵐ[π] F) (hH : g =ᵐ[π] H) (k : K) :
    ⟪Lp.compMeasurePreserving (act k) (hact k) f, g⟫_ℂ =
      ∫ x, (starRingEnd ℂ) (F (act k x)) * H x ∂π := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hH, Lp.coeFn_compMeasurePreserving f (hact k),
    (hact k).quasiMeasurePreserving.ae hF] with x h1 h2 h3
  rw [h2, Function.comp_apply, h1, h3, RCLike.inner_apply, mul_comm]

variable (hm : Measurable fun p : K × X ↦ act p.1 p.2) (hν : ∫⁻ k, ν k ∂μ = 1)
  (hνm : Measurable ν)

include hm hν hνm in
theorem integrable_averageInner [SFinite π] (f g : Lp ℂ 2 π) :
    Integrable (fun k ↦ ((ν k).toReal : ℂ) *
      ⟪Lp.compMeasurePreserving (act k) (hact k) f, g⟫_ℂ) μ := by
  have hf := Lp.aestronglyMeasurable f
  have hg := Lp.aestronglyMeasurable g
  have hfm := hf.stronglyMeasurable_mk
  have hgm := hg.stronglyMeasurable_mk
  have h1 : Integrable (fun k ↦ ((ν k).toReal : ℂ)) μ :=
    (integrable_toReal_of_lintegral_ne_top hνm.aemeasurable
      (by rw [hν]; exact ENNReal.one_ne_top)).ofReal
  have h2 : StronglyMeasurable fun k ↦
      ∫ x, (starRingEnd ℂ) (hf.mk f (act k x)) * hg.mk g x ∂π := by
    refine MeasureTheory.StronglyMeasurable.integral_prod_right' (f := fun p : K × X ↦
      (starRingEnd ℂ) (hf.mk f (act p.1 p.2)) * hg.mk g p.2) ?_
    exact (Complex.continuous_conj.comp_stronglyMeasurable (hfm.comp_measurable hm)).mul
      (hgm.comp_measurable measurable_snd)
  refine h1.mul_bdd (c := ‖f‖ * ‖g‖) ?_ (.of_forall fun k ↦ ?_)
  · simp only [inner_comp_eq hact f g hf.ae_eq_mk hg.ae_eq_mk]
    exact h2.aestronglyMeasurable
  · refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [Lp.norm_compMeasurePreserving]

include hm hν hνm in
theorem norm_averageInner_le [SFinite π] (f g : Lp ℂ 2 π) :
    ‖averageInner μ ν hact f g‖ ≤ ‖f‖ * ‖g‖ := by
  have h1 : Integrable (fun k ↦ (ν k).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hνm.aemeasurable (by rw [hν]; exact ENNReal.one_ne_top)
  have h2 : ∫ k, (ν k).toReal ∂μ = 1 := by
    rw [integral_toReal hνm.aemeasurable (ae_lt_top hνm (by rw [hν]; exact ENNReal.one_ne_top)), hν,
      ENNReal.toReal_one]
  refine (norm_integral_le_of_norm_le (h1.mul_const (‖f‖ * ‖g‖)) (.of_forall fun k ↦ ?_)).trans_eq
    (by rw [integral_mul_const, h2, one_mul])
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq ?_) ENNReal.toReal_nonneg
  rw [Lp.norm_compMeasurePreserving]

/-- The form as a bounded functional of the second function. -/
def averageFunctional [SFinite π] (f : Lp ℂ 2 π) : Lp ℂ 2 π →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := averageInner μ ν hact f
      map_add' := fun g g' ↦ by
        simp only [averageInner, inner_add_right, mul_add]
        exact integral_add (integrable_averageInner hact hm hν hνm f g)
          (integrable_averageInner hact hm hν hνm f g')
      map_smul' := fun c g ↦ by
        simp only [averageInner, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun k ↦ by ring) }
    ‖f‖ (norm_averageInner_le hact hm hν hνm f)

include hm hν hνm in
/-- The energy by the form of the average. -/
theorem densityForm_eq_averageInner [SFinite π] (f : Lp ℂ 2 π) :
    densityForm μ ν hact f = ‖f‖ ^ 2 - (averageInner μ ν hact f f).re := by
  have h1 := integrable_averageInner (μ := μ) hact hm hν hνm f f
  rw [densityForm, averageInner, ← RCLike.re_eq_complex_re, ← integral_re h1]
  congr 1
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
  rw [← inner_conj_symm, Complex.conj_re]

include hm hν hνm in
/-- **The energy in a basis of eigenfunctions.** -/
theorem hasSum_densityForm [SFinite π] {ι : Type*} (B : HilbertBasis ι ℂ (Lp ℂ 2 π)) {c : ι → ℝ}
    (hB : ∀ f i, averageInner μ ν hact f (B i) = c i * ⟪f, B i⟫_ℂ) (f : Lp ℂ 2 π) :
    HasSum (fun i ↦ (1 - c i) * ‖⟪B i, f⟫_ℂ‖ ^ 2) (densityForm μ ν hact f) := by
  have key : ∀ (L : Lp ℂ 2 π →L[ℂ] ℂ) (a : ι → ℝ), (∀ i, L (B i) = a i * ⟪f, B i⟫_ℂ) →
      HasSum (fun i ↦ a i * ‖⟪B i, f⟫_ℂ‖ ^ 2) (L f).re := fun L a hL ↦ by
    have h1 := Complex.hasSum_re ((B.hasSum_repr f).mapL L)
    have h2 : ∀ i, (L (B.repr f i • B i)).re = a i * ‖⟪B i, f⟫_ℂ‖ ^ 2 := fun i ↦ by
      rw [map_smul, hL, B.repr_apply_apply, smul_eq_mul, mul_left_comm, Complex.re_ofReal_mul,
        ← inner_conj_symm f (B i), Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [h2] using h1
  have h1 := key (averageFunctional (μ := μ) hact hm hν hνm f) c (hB f)
  have h2 := key (innerSL ℂ f) (fun _ ↦ 1) fun i ↦ by simp
  have h3 : ((innerSL ℂ f) f).re = ‖f‖ ^ 2 := by
    rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h3] at h2
  rw [densityForm_eq_averageInner hact hm hν hνm]
  have h4 := h2.sub h1
  simp only [← sub_mul] at h4
  exact h4

include hm hν hνm in
/-- **A bounded eigenfunction of the average.** The transformation `act' k` is the inverse of
`act k`. -/
theorem averageInner_eq_mul [IsFiniteMeasure π] [SFinite μ] {act' : K → X → X}
    (hinv : ∀ k x, act' k (act k x) = x) (hm' : Measurable fun p : K × X ↦ act' p.1 p.2)
    {b : X → ℂ} (hb : Measurable b) {M : ℝ} (hM : ∀ x, ‖b x‖ ≤ M) {c : ℂ}
    (hc : ∀ x, ∫ k, ((ν k).toReal : ℂ) * b (act' k x) ∂μ = c * b x) {g : Lp ℂ 2 π}
    (hg : g =ᵐ[π] b) (f : Lp ℂ 2 π) : averageInner μ ν hact f g = c * ⟪f, g⟫_ℂ := by
  have hf := Lp.aestronglyMeasurable f
  set F := hf.mk f with hF
  have hFm : StronglyMeasurable F := hf.stronglyMeasurable_mk
  have hFi : Integrable F π := ((Lp.memLp f).integrable one_le_two).congr hf.ae_eq_mk
  have h0 : Integrable (fun k ↦ ((ν k).toReal : ℂ)) μ :=
    (integrable_toReal_of_lintegral_ne_top hνm.aemeasurable
      (by rw [hν]; exact ENNReal.one_ne_top)).ofReal
  have h1 : ∀ k, ⟪Lp.compMeasurePreserving (act k) (hact k) f, g⟫_ℂ =
      ∫ x, (starRingEnd ℂ) (F x) * b (act' k x) ∂π := fun k ↦ by
    rw [inner_comp_eq hact f g hf.ae_eq_mk hg]
    have h2 : Measurable fun x ↦ (starRingEnd ℂ) (F x) * b (act' k x) :=
      (Complex.continuous_conj.measurable.comp hFm.measurable).mul
        (hb.comp (hm'.comp measurable_prodMk_left))
    have h3 := integral_map (hact k).measurable.aemeasurable (μ := π)
      (f := fun x ↦ (starRingEnd ℂ) (F x) * b (act' k x)) h2.aestronglyMeasurable
    rw [(hact k).map_eq] at h3
    rw [h3]
    simp only [hinv]
    rfl
  have h4 : ⟪f, g⟫_ℂ = ∫ x, (starRingEnd ℂ) (F x) * b x ∂π := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg, hf.ae_eq_mk] with x h5 h6
    rw [RCLike.inner_apply, h5, h6, mul_comm]
  have h5 : Integrable (fun p : K × X ↦ ((ν p.1).toReal : ℂ) *
      ((starRingEnd ℂ) (F p.2) * b (act' p.1 p.2))) (μ.prod π) := by
    have h6 : Integrable (fun p : K × X ↦ ((ν p.1).toReal : ℂ) * (starRingEnd ℂ) (F p.2))
        (μ.prod π) := h0.mul_prod ((Complex.conjLIE.integrable_comp_iff).2 hFi)
    refine (h6.mul_bdd (c := M) (hb.comp hm').aestronglyMeasurable
      (.of_forall fun p ↦ hM _)).congr (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply]
    ring
  rw [averageInner, h4, ← integral_const_mul]
  simp only [h1, ← integral_const_mul]
  rw [integral_integral_swap h5]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only
  rw [mul_left_comm, ← hc, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun k ↦ by ring)

end LGT

end

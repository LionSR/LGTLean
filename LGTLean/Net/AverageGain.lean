/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantL2

/-!
# The projection on invariant functions as an average

Let a probability space `K` act on a probability space `X` by transformations `act k` that preserve
the measure, such that the average over `k` is an invariant function, for instance a compact group
with its Haar measure. For a function `F ≥ 0` let

`averageGain F = ∫ dk ∫ dx F(x) F(act k x)`.

* `LGT.sq_norm_projection_le_averageGain`: `‖P f‖² ≤ averageGain |f|` for `f ∈ L²`, `P` the
  projection on the invariant functions.
* `LGT.averageGain_le_sq_norm_projection`: equality if `f ≥ 0`.

So in an energy `Σ_i w_i ‖f - P_i f‖²` the absolute value of a function has at most the energy of
the function, and it is given by integrals of a function with values in `[0, ∞]`.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT

/-- The inequality of Cauchy and Schwarz for functions with values in `[0, ∞]`. -/
theorem sq_lintegral_mul_le {X : Type*} [MeasurableSpace X] {π : Measure X} {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f π) (hg : AEMeasurable g π) :
    (∫⁻ x, f x * g x ∂π) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂π) * ∫⁻ x, g x ^ 2 ∂π := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq π Real.HolderConjugate.two_two hf hg
  refine (pow_le_pow_left' h1 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- The root of the inequality of Cauchy and Schwarz. -/
theorem lintegral_mul_le_sqrt {X : Type*} [MeasurableSpace X] {π : Measure X} {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f π) (hg : AEMeasurable g π) :
    ∫⁻ x, f x * g x ∂π ≤
      (∫⁻ x, f x ^ 2 ∂π) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂π) ^ (1 / 2 : ℝ) := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq π Real.HolderConjugate.two_two hf hg
  simpa only [Pi.mul_apply, ENNReal.rpow_ofNat] using h1

theorem sq_sqrt (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable {K X : Type*} [MeasurableSpace K] [MeasurableSpace X] {π : Measure X} {ν : Measure K}
  {act : K → X → X}

/-- **The mean product** of a function and its transforms. -/
def averageGain (π : Measure X) (ν : Measure K) (act : K → X → X) (F : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ k, ∫⁻ x, F x * F (act k x) ∂π ∂ν

theorem averageGain_congr [SFinite π] (hact : ∀ k, MeasurePreserving (act k) π π)
    {F F' : X → ℝ≥0∞} (h : F =ᵐ[π] F') : averageGain π ν act F = averageGain π ν act F' := by
  refine lintegral_congr fun k ↦ lintegral_congr_ae ?_
  filter_upwards [h, (hact k).quasiMeasurePreserving.ae h] with x h1 h2
  rw [h1, h2]

/-- The average over the transformations is invariant. -/
structure IsAveraging (π : Measure X) (ν : Measure K) (act : K → X → X) : Prop where
  preserving : ∀ k, MeasurePreserving (act k) π π
  measurable : Measurable fun p : K × X ↦ act p.1 p.2
  average : ∀ (k : K) (x : X) (F : X → ℝ≥0∞), Measurable F →
    ∫⁻ k', F (act k' (act k x)) ∂ν = ∫⁻ k', F (act k' x) ∂ν

namespace IsAveraging

variable [IsProbabilityMeasure ν] [SFinite π] (H : IsAveraging π ν act) {F : X → ℝ≥0∞}
include H

omit [SFinite π] in
theorem measurable_average (hF : Measurable F) : Measurable fun x ↦ ∫⁻ k, F (act k x) ∂ν :=
  (hF.comp (H.measurable.comp measurable_swap)).lintegral_prod_right'

/-- An invariant function against a function and against its average. -/
theorem lintegral_mul_average (hF : Measurable F) {g : X → ℝ≥0∞} (hg : AEMeasurable g π)
    (hinv : ∀ k, ∀ᵐ x ∂π, g (act k x) = g x) :
    ∫⁻ x, g x * ∫⁻ k, F (act k x) ∂ν ∂π = ∫⁻ x, g x * F x ∂π := by
  have h1 : ∀ k, ∫⁻ x, g x * F x ∂π = ∫⁻ x, g x * F (act k x) ∂π := fun k ↦ by
    refine ((H.preserving k).lintegral_comp' (hg.mul hF.aemeasurable)).symm.trans
      (lintegral_congr_ae ?_)
    filter_upwards [hinv k] with x hx
    rw [Pi.mul_apply, hx]
  calc _ = ∫⁻ x, ∫⁻ k, g x * F (act k x) ∂ν ∂π := lintegral_congr fun x ↦
        (lintegral_const_mul _ (hF.comp (H.measurable.comp measurable_prodMk_right))).symm
    _ = ∫⁻ k, ∫⁻ x, g x * F (act k x) ∂π ∂ν := lintegral_lintegral_swap
        ((hg.comp_fst).mul (hF.comp (H.measurable.comp measurable_swap)).aemeasurable)
    _ = ∫⁻ k, ∫⁻ x, g x * F x ∂π ∂ν := lintegral_congr fun k ↦ (h1 k).symm
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- The mean product is the square norm of the average. -/
theorem averageGain_eq (hF : Measurable F) :
    averageGain π ν act F = ∫⁻ x, (∫⁻ k, F (act k x) ∂ν) ^ 2 ∂π := by
  have h1 := H.lintegral_mul_average hF (H.measurable_average hF).aemeasurable
    fun k ↦ .of_forall fun x ↦ H.average k x F hF
  simp only [sq]
  rw [h1, averageGain, lintegral_lintegral_swap
    ((hF.comp measurable_snd).mul (hF.comp H.measurable)).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have h2 : Measurable fun k ↦ F (act k x) := hF.comp (H.measurable.comp measurable_prodMk_right)
  rw [lintegral_const_mul _ h2, mul_comm]

omit [SFinite π] in
/-- The mean product is at most the square norm. -/
theorem averageGain_le (hF : Measurable F) : averageGain π ν act F ≤ ∫⁻ x, F x ^ 2 ∂π := by
  refine (lintegral_mono (g := fun _ ↦ ∫⁻ x, F x ^ 2 ∂π) fun k ↦ ?_).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])
  refine (lintegral_mul_le_sqrt hF.aemeasurable
    (hF.comp (H.preserving k).measurable).aemeasurable).trans (le_of_eq ?_)
  have h1 := (H.preserving k).lintegral_comp (hF.pow_const 2)
  rw [show ∫⁻ x, (F ∘ act k) x ^ 2 ∂π = ∫⁻ x, F x ^ 2 ∂π from h1, ← sq, sq_sqrt]

end IsAveraging

theorem lintegral_sq_lt_top (f : Lp ℂ 2 π) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂π < ∞ := by
  rw [← ofReal_sq_norm_L2]
  exact ENNReal.ofReal_lt_top

theorem ae_ne_top {u : X → ℝ≥0∞} (hu : Measurable u) (h : ∫⁻ x, u x ^ 2 ∂π < ∞) :
    ∀ᵐ x ∂π, u x ≠ ∞ :=
  (ae_lt_top (hu.pow_const 2) h.ne).mono fun x hx h' ↦ by simp [h'] at hx

/-- A function with values in `[0, ∞]` as an element of `L²`. -/
theorem memLp_toReal {u : X → ℝ≥0∞} (hu : Measurable u) (h : ∫⁻ x, u x ^ 2 ∂π < ∞) :
    MemLp (fun x ↦ ((u x).toReal : ℂ)) 2 π := by
  have h3 := (Complex.measurable_ofReal.comp hu.ennreal_toReal).aestronglyMeasurable (μ := π)
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top h3).2 ?_
  refine (le_of_eq (lintegral_congr_ae ?_)).trans_lt h
  filter_upwards [ae_ne_top hu h] with x hx
  rw [Function.comp_apply, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  norm_num

/-- **The projection on the invariant functions** is at most the mean product of the absolute
value. -/
theorem sq_norm_projection_le_averageGain [IsProbabilityMeasure ν] [SFinite π]
    (H : IsAveraging π ν act) (f : Lp ℂ 2 π) :
    ENNReal.ofReal (‖(invariantL2 H.preserving).starProjection f‖ ^ 2) ≤
      averageGain π ν act fun x ↦ ‖f x‖ₑ := by
  have hfm : AEMeasurable (fun x ↦ ‖f x‖ₑ) π := (Lp.aestronglyMeasurable f).eNorm
  set F := hfm.mk _ with hF
  have hFm : Measurable F := hfm.measurable_mk
  have hFe : (fun x ↦ ‖f x‖ₑ) =ᵐ[π] F := hfm.ae_eq_mk
  rw [averageGain_congr H.preserving hFe]
  set K := invariantL2 H.preserving
  set g := K.starProjection f with hg
  have hgm : AEMeasurable (fun x ↦ ‖g x‖ₑ) π := (Lp.aestronglyMeasurable g).eNorm
  have hinv : ∀ k, ∀ᵐ x ∂π, ‖g (act k x)‖ₑ = ‖g x‖ₑ := fun k ↦ by
    filter_upwards [mem_invariantL2_iff.1 (K.starProjection_apply_mem f) k] with x hx
    exact congrArg _ hx
  set N := ENNReal.ofReal (‖g‖ ^ 2) with hN
  have h1 : N ≤ ∫⁻ x, ‖g x‖ₑ * F x ∂π := by
    have h2 : ⟪g, f⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
      have h3 := K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem f)
      rw [← hg] at h3
      rw [← h3, Submodule.inner_starProjection_left_eq_right, ← hg, h3,
        inner_self_eq_norm_sq_to_K]
      norm_num
    have h3 : N = ‖⟪g, f⟫_ℂ‖ₑ := by
      rw [h2, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [h3, L2.inner_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [hFe] with x hx
    rw [← hx, RCLike.inner_apply, eNorm_mul, mul_comm, ← ofReal_norm (starRingEnd ℂ (g x)),
      RCLike.norm_conj, ofReal_norm]
  rw [← H.lintegral_mul_average hFm hgm hinv] at h1
  have h4 := (pow_le_pow_left' h1 2).trans
    (sq_lintegral_mul_le hgm (H.measurable_average hFm).aemeasurable)
  rw [← H.averageGain_eq hFm, ← ofReal_sq_norm_L2, ← hN, sq] at h4
  by_cases h0 : N = 0
  · rw [h0]; exact bot_le
  · exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 h4

/-- **The projection on the invariant functions** is at least the mean product for a function with
values in `[0, ∞)`. -/
theorem averageGain_le_sq_norm_projection [IsProbabilityMeasure ν] [SFinite π]
    (H : IsAveraging π ν act) {F : X → ℝ≥0∞} (hF : Measurable F) {f : Lp ℂ 2 π}
    (hf : ∀ᵐ x ∂π, f x = ((F x).toReal : ℂ)) (hN : ∫⁻ x, F x ^ 2 ∂π < ∞) :
    averageGain π ν act F ≤
      ENNReal.ofReal (‖(invariantL2 H.preserving).starProjection f‖ ^ 2) := by
  set K := invariantL2 H.preserving
  set a : X → ℝ≥0∞ := fun x ↦ ∫⁻ k, F (act k x) ∂ν with ha
  have ham : Measurable a := H.measurable_average hF
  have h1 : averageGain π ν act F = ∫⁻ x, a x ^ 2 ∂π := H.averageGain_eq hF
  have h2 : ∫⁻ x, a x ^ 2 ∂π < ∞ := h1 ▸ (H.averageGain_le hF).trans_lt hN
  have hmem := memLp_toReal ham h2
  set g : Lp ℂ 2 π := hmem.toLp _ with hg
  have hge : ∀ᵐ x ∂π, g x = ((a x).toReal : ℂ) := hmem.coeFn_toLp
  have hgK : g ∈ K := mem_invariantL2_iff.2 fun k ↦ by
    filter_upwards [hge, (H.preserving k).quasiMeasurePreserving.ae hge] with x h3 h4
    rw [Function.comp_apply, h3, h4, ha]
    simp only [H.average k x F hF]
  set A := averageGain π ν act F
  have hgn : ENNReal.ofReal (‖g‖ ^ 2) = A := by
    rw [ofReal_sq_norm_L2, h1]
    refine lintegral_congr_ae ?_
    filter_upwards [hge, ae_ne_top ham h2] with x h3 hx
    rw [h3, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx]
  have h5 : ⟪g, f⟫_ℂ = (A.toReal : ℂ) := by
    have h6 : A = ∫⁻ x, a x * F x ∂π := by
      rw [← H.lintegral_mul_average hF ham.aemeasurable fun k ↦ .of_forall fun x ↦
        H.average k x F hF, h1]
      simp only [sq, ha]
    rw [L2.inner_def, h6, ← integral_toReal (f := fun x ↦ a x * F x) (ham.mul hF).aemeasurable,
      ← integral_complex_ofReal]
    · refine integral_congr_ae ?_
      filter_upwards [hge, hf] with x h3 h4
      rw [h3, h4, RCLike.inner_apply, Complex.conj_ofReal, ENNReal.toReal_mul]
      push_cast
      ring
    · filter_upwards [ae_ne_top ham h2, ae_ne_top hF hN] with x h3 h4
      exact ENNReal.mul_lt_top h3.lt_top h4.lt_top
  have h7 : A.toReal ≤ ‖g‖ * ‖K.starProjection f‖ := by
    have h8 : ⟪g, f⟫_ℂ = ⟪g, K.starProjection f⟫_ℂ := by
      rw [← Submodule.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.2 hgK]
    have h9 := norm_inner_le_norm (𝕜 := ℂ) g (K.starProjection f)
    rwa [← h8, h5, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg] at h9
  have hAt : A ≠ ∞ := h1 ▸ h2.ne
  have h10 : A.toReal = ‖g‖ ^ 2 := by rw [← hgn, ENNReal.toReal_ofReal (sq_nonneg _)]
  refine (ENNReal.le_ofReal_iff_toReal_le hAt (sq_nonneg _)).2 ?_
  rw [h10] at h7 ⊢
  rcases (norm_nonneg g).eq_or_lt with h0 | h0
  · rw [← h0, sq, mul_zero]; exact sq_nonneg _
  · refine pow_le_pow_left₀ h0.le ?_ 2
    exact le_of_mul_le_mul_left (by rwa [← sq]) h0

/-- **The projection on the functions with support in `S`** is the multiplication by the indicator
of `S`. -/
theorem coeFn_starProjection_supportedL2 {S : Set X} (hS : MeasurableSet S) (f : Lp ℂ 2 π) :
    (supportedL2 π S).starProjection f =ᵐ[π] S.indicator f := by
  have hmem : MemLp (S.indicator f) 2 π := (Lp.memLp f).indicator hS.nullMeasurableSet
  set g : Lp ℂ 2 π := hmem.toLp _ with hg
  have hge : g =ᵐ[π] S.indicator f := hmem.coeFn_toLp
  have h1 : (supportedL2 π S).starProjection f = g := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun u hu ↦ ?_
    · refine (mem_supportedL2_iff hS).2 ?_
      filter_upwards [hge] with x hx h2
      rw [hx, Set.indicator_of_notMem h2]
    · rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hge, (mem_supportedL2_iff hS).1 hu, Lp.coeFn_sub f g] with x hx h2 h3
      rw [h3, Pi.sub_apply, hx]
      by_cases h4 : x ∈ S
      · simp [h4]
      · simp [h2 h4]
  rw [h1]
  exact hge

/-- The norm of this projection. -/
theorem sq_norm_projection_supportedL2 {S : Set X} (hS : MeasurableSet S) (f : Lp ℂ 2 π) :
    ENNReal.ofReal (‖(supportedL2 π S).starProjection f‖ ^ 2) = ∫⁻ x in S, ‖f x‖ₑ ^ 2 ∂π := by
  rw [ofReal_sq_norm_L2, ← lintegral_indicator hS]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_starProjection_supportedL2 hS f] with x hx
  rw [hx]
  by_cases h4 : x ∈ S <;> simp [h4]

end LGT

end

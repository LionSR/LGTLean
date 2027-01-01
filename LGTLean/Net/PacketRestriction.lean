/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntervalPacket

/-!
# Restricting the energy of a uniform packet

Starting with one given packet, retain only the lower part of its interval.
The omitted squared norm is the fraction of the interval removed.
The resulting states after normalization have the narrower uniform law at
all times. No extra choice of packet from the band is needed.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

section Phase

variable (a w : ℝ) [hw : Fact (0 < w)]

private def slice (b : ℝ) : Set (AddCircle w) :=
  {z | (AddCircle.equivIoc w a z).val ≤ a + b}

private theorem measurableSet_slice (b : ℝ) : MeasurableSet (slice a w b) :=
  measurableSet_le (measurable_subtypeVal.comp (AddCircle.measurableEquivIoc w a).measurable)
    measurable_const

/-- The phase on an initial subinterval, extended by zero to the full circle. -/
def intervalPart (b t : ℝ) : Lp ℂ 2 (@AddCircle.haarAddCircle w hw) :=
  ((memLp_intervalPhase a w t).indicator (measurableSet_slice a w b).nullMeasurableSet).toLp _

private theorem coe_intervalPart (b t : ℝ) :
    intervalPart a w b t =ᵐ[AddCircle.haarAddCircle]
      (slice a w b).indicator (intervalPhase a w t) :=
  ((memLp_intervalPhase a w t).indicator (measurableSet_slice a w b).nullMeasurableSet).coeFn_toLp

theorem intervalPart_self (t : ℝ) : intervalPart a w w t = intervalWave a w t := by
  apply Lp.ext
  filter_upwards [coe_intervalPart a w w t, coe_intervalWave a w t] with z h₁ h₂
  rw [h₁, h₂]
  exact indicator_of_mem (show z ∈ slice a w w from (AddCircle.equivIoc w a z).property.2) _

private theorem intervalPart_eval {e : ℝ} (he : e ∈ Ioc a (a + w)) (b t : ℝ) :
    (slice a w b).indicator (intervalPhase a w t) e =
      if e ≤ a + b then Complex.exp (-(t : ℂ) * e * Complex.I) else 0 := by
  by_cases hb : e ≤ a + b
  · rw [ite_eq_left hb, indicator_of_mem, intervalPhase, AddCircle.liftIoc_coe_apply he]
    simpa [slice, AddCircle.equivIoc_coe_eq he] using hb
  · rw [ite_eq_right hb, indicator_of_notMem]
    simpa [slice, AddCircle.equivIoc_coe_eq he] using hb

theorem inner_intervalPart {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hbw : b ≤ w) (s t : ℝ) :
    ⟪intervalPart a w c s, intervalPart a w b t⟫_ℂ =
      (↑(b / w) : ℂ) * charFun (intervalLaw a b) (s - t) := by
  rw [L2.inner_def]
  trans ∫ z, ⟪(slice a w c).indicator (intervalPhase a w s) z,
      (slice a w b).indicator (intervalPhase a w t) z⟫_ℂ ∂AddCircle.haarAddCircle
  · apply integral_congr_ae
    filter_upwards [coe_intervalPart a w c s, coe_intervalPart a w b t] with z hs ht
    rw [hs, ht]
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage w a]
  let f (e : ℝ) := Complex.exp (↑(s - t) * (e : ℂ) * Complex.I)
  trans w⁻¹ • ∫ e in Ioc a (a + w), (Ioc a (a + b)).indicator f e
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro e he
    simp only [intervalPart_eval a w he]
    by_cases h : e ≤ a + b
    · have h' := h.trans (add_le_add_right hbc a)
      rw [ite_eq_left h', ite_eq_left h, indicator_of_mem (show e ∈ Ioc a (a + b) from ⟨he.1, h⟩)]
      simp only [f, RCLike.inner_apply, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_add, Complex.ofReal_sub]
      congr 1
      ring
    · rw [ite_eq_right h, inner_zero_right, indicator_of_notMem (by exact fun he ↦ h he.2)]
  have hs : Ioc a (a + b) ⊆ Ioc a (a + w) := Ioc_subset_Ioc le_rfl (by gcongr)
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hs,
    charFun_apply_real, intervalLaw, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hb.le, Complex.real_smul, Complex.real_smul]
  unfold f
  push_cast
  have hw' := hw.out
  field_simp
  congr 1
  funext e
  congr 1
  ring

end Phase

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : UnitaryFlow K} {x : K} {a w : ℝ}

/-- For a retained fraction `r` of the energy interval one can split the trajectory
of a given packet into a multiple of a normalized trajectory of width `r * w` and
a uniform squared error `1 - r`. -/
theorem IsIntervalPacket.exists_restriction [CompleteSpace K] (hx : U.IsIntervalPacket x a w)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ y : K, U.IsIntervalPacket y a (r * w) ∧
      ∀ t, ‖U t x - (√r : ℂ) • U t y‖ ^ 2 = 1 - r := by
  have hw := hx.width_pos
  have : Fact (0 < w) := ⟨hw⟩
  have : IsProbabilityMeasure (intervalLaw a w) := intervalLaw_probability a hw
  have hb : 0 < r * w := mul_pos hr hw
  have hbw : r * w ≤ w := mul_le_of_le_one_left hw.le hr'
  have := intervalLaw_probability a hb
  obtain ⟨V, hV⟩ := exists_interval_isometry (y := fun t ↦ U t x) hx.inner
  let v := intervalPart a w (r * w)
  have he (s t : ℝ) : ⟪v s, v t⟫_ℂ =
      r * charFun (intervalLaw a (r * w)) (s - t) := by
    rw [inner_intervalPart a w hb le_rfl hbw, mul_div_cancel_right₀ _ hw.ne']
  have hp : (√r : ℂ) ≠ 0 := by positivity
  have ht (t : ℝ) : V (v t) = U t (V (v 0)) := by
    apply interval_isometry_eq V (a := a)
    · intro n
      rw [hV, ← neg_neg t, ← U.inner_apply_left, neg_neg, ← U.map_add, ← hV,
        V.inner_map_map, ← intervalPart_self, ← intervalPart_self a w (-↑n * (2 * π / w))]
      simp only [v, inner_intervalPart a w hb hbw hbw]
      ring_nf
    rw [(U t).inner_map_map, V.inner_map_map, he, he, sub_self, sub_self]
  refine ⟨(√r : ℂ)⁻¹ • V (v 0), ⟨hb, fun t ↦ ?_⟩, fun t ↦ ?_⟩
  · rw [map_smul, ← ht, inner_smul_left, inner_smul_right, V.inner_map_map, he, zero_sub,
      map_inv₀, Complex.conj_ofReal]
    have hs : (√r : ℂ) ^ 2 = r := by exact_mod_cast Real.sq_sqrt hr.le
    field_simp
    rw [hs]
  · rw [map_smul, ← ht, smul_inv_smul₀ hp, ← hV, ← map_sub, V.norm_map]
    have h₁ : ⟪intervalWave a w t, intervalWave a w t⟫_ℂ = 1 := by
      rw [inner_intervalWave]
      simp
    have h₂ : ⟪v t, v t⟫_ℂ = r := by rw [he]; simp
    have h₃ : ⟪intervalWave a w t, v t⟫_ℂ = r := by
      rw [← intervalPart_self]
      simp [v, inner_intervalPart a w hb hbw hbw, mul_div_cancel_right₀ _ hw.ne']
    have h₁' := congrArg Complex.re h₁
    have h₂' := congrArg Complex.re h₂
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] at h₁'
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_re] at h₂'
    rw [norm_sub_sq (𝕜 := ℂ), h₁', h₂', h₃, RCLike.re_to_complex, Complex.ofReal_re]
    ring

end ManyBody.UnitaryFlow

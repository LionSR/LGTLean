/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.FourierMoment
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Asymptotic velocity of an arbitrary scalar wave packet

The characteristic function of the scaled position is an overlap with a
translate in momentum space, through an angle inversely proportional to
time. The shift of the initial packet tends to zero in norm. The difference
of the dynamical phases tends pointwise to the group velocity times the
test frequency. No differentiability of the initial packet is required.
-/

open Filter ManyBody MeasureTheory Topology UnitAddTorus
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace LGT

variable {D : ℕ}

/-- Translation in the momentum variable, with angles in radians. -/
def shiftMomentum (j : Fin D) (r : ℝ) (f : Lp ℂ 2 (momentumMeasure D)) :
    Lp ℂ 2 (momentumMeasure D) :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right _ (momentumShift j r)) f

theorem shiftMomentum_ae (j : Fin D) (r : ℝ) (f : Lp ℂ 2 (momentumMeasure D)) :
    ∀ᵐ t ∂momentumMeasure D, shiftMomentum j r f t = f (t + momentumShift j r) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right _ _)

theorem tendsto_shiftMomentum (j : Fin D) (f : Lp ℂ 2 (momentumMeasure D)) :
    Tendsto (fun r ↦ shiftMomentum j r f) (𝓝 0) (𝓝 f) := by
  let g : C(ℝ × UnitAddTorus (Fin D), UnitAddTorus (Fin D)) :=
    ⟨fun p ↦ p.2 + momentumShift j p.1,
      continuous_snd.add ((continuous_momentumShift j).comp continuous_fst)⟩
  have h : Continuous (fun r ↦ shiftMomentum j r f) :=
    continuous_const.compMeasurePreservingLp g.curry.continuous
      (fun r ↦ measurePreserving_add_right (momentumMeasure D) (momentumShift j r)) (by norm_num)
  have h₀ : shiftMomentum j 0 f = f :=
    Lp.ext ((shiftMomentum_ae j 0 f).mono fun t ht ↦ by simpa [momentumShift_zero] using ht)
  simpa [h₀] using h.tendsto 0

variable {E v : UnitAddTorus (Fin D) → ℝ} {j : Fin D}

/-- The finite difference across a momentum shift of size `ξ/u`. -/
theorem IsGroupVelocity.tendsto_difference (h : IsGroupVelocity E j v) (ξ : ℝ)
    (t : UnitAddTorus (Fin D)) :
    Tendsto (fun u : ℝ ↦ u * (E (t + momentumShift j (ξ / u)) - E t)) atTop (𝓝 (ξ * v t)) := by
  by_cases hξ : ξ = 0
  · simp [hξ, momentumShift_zero]
  have hr : Tendsto (fun u : ℝ ↦ ξ / u) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ξ
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu using div_ne_zero hξ hu.ne'
  have hd := (h.deriv t 0).tendsto_slope_zero
  simp only [zero_add, momentumShift_zero, add_zero, smul_eq_mul] at hd
  refine ((hd.comp hr).const_mul ξ).congr fun u ↦ ?_
  simp only [Function.comp_apply, inv_div]
  field_simp


private theorem inner_phase_mul (a b u : ℝ) (x : ℂ) :
    ⟪Complex.exp (-Complex.I * u * a) * x, Complex.exp (-Complex.I * u * b) * x⟫_ℂ =
      Complex.exp ((u * (a - b) : ℝ) * Complex.I) * (‖x‖ ^ 2 : ℝ) := by
  rw [RCLike.inner_apply, map_mul, ← Complex.exp_conj, map_mul, map_mul, map_neg,
    Complex.conj_I, neg_neg, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  rw [← Complex.mul_conj']
  have he : (u : ℂ) * (a - b) * Complex.I =
      -Complex.I * u * b + Complex.I * u * a := by ring
  rw [he, Complex.exp_add]
  ring

private theorem tendsto_integral_difference (h : IsGroupVelocity E j v)
    (f : Lp ℂ 2 (momentumMeasure D)) (ξ : ℝ) :
    Tendsto (fun u : ℝ ↦ ∫ t, Complex.exp
      ((u * (E (t + momentumShift j (ξ / u)) - E t) : ℝ) * Complex.I) *
        (‖f t‖ ^ 2 : ℝ) ∂momentumMeasure D) atTop
      (𝓝 (∫ t, Complex.exp ((ξ * v t : ℝ) * Complex.I) * (‖f t‖ ^ 2 : ℝ) ∂momentumMeasure D)) := by
  have hf : MemLp (fun t ↦ f t) ((2 : ℕ) : ℝ≥0∞) (momentumMeasure D) := by
    push_cast
    exact Lp.memLp _
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun u ↦ ?_)
    (Eventually.of_forall fun u ↦ Eventually.of_forall fun t ↦ ?_)
    (hf.integrable_norm_pow (by decide)) (Eventually.of_forall fun t ↦ ?_)
  · have hm := h.measurable
    have hn := (Lp.stronglyMeasurable f).measurable
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · simp [Complex.norm_exp, Complex.norm_real]
  · have ht := (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp
        (h.tendsto_difference ξ t)).mul_const Complex.I)
    exact ht.mul_const (((‖f t‖ ^ 2 : ℝ) : ℂ))


/-- **Limit of the characteristic overlap** for every initial wave function in
`L²`. The dynamical phase relates `y u` to the initial wave function `f`. -/
theorem IsGroupVelocity.tendsto_inner_shift (h : IsGroupVelocity E j v)
    (f : Lp ℂ 2 (momentumMeasure D)) (y : ℝ → Lp ℂ 2 (momentumMeasure D))
    (hy : ∀ u, ∀ᵐ t ∂momentumMeasure D, y u t = Complex.exp (-Complex.I * u * E t) * f t)
    (ξ : ℝ) :
    Tendsto (fun u : ℝ ↦ ⟪shiftMomentum j (ξ / u) (y u), y u⟫_ℂ) atTop
      (𝓝 (∫ t, Complex.exp ((ξ * v t : ℝ) * Complex.I) * (‖f t‖ ^ 2 : ℝ) ∂momentumMeasure D)) := by
  let φ := fun (u : ℝ) t ↦ Complex.exp (-Complex.I * u * E (t + momentumShift j (ξ / u)))
  have hφ (u t) : ‖φ u t‖ = 1 := by simp [φ, Complex.norm_exp]
  have hg (u) : MemLp (fun t ↦ φ u t * f t) 2 (momentumMeasure D) := by
    refine (Lp.memLp f).mono ?_ (Eventually.of_forall fun t ↦ ?_)
    · have hm := h.measurable
      have hn := (Lp.stronglyMeasurable f).measurable
      dsimp only [φ]
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · rw [norm_mul, hφ, one_mul]
  let g := fun u ↦ (hg u).toLp _
  have hlim : Tendsto (fun u ↦ ⟪g u, y u⟫_ℂ) atTop
      (𝓝 (∫ t, Complex.exp ((ξ * v t : ℝ) * Complex.I) * (‖f t‖ ^ 2 : ℝ) ∂momentumMeasure D)) := by
    refine (tendsto_integral_difference h f ξ).congr fun u ↦ ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hg u).coeFn_toLp, hy u] with t ht ht'
    dsimp only [g]
    rw [ht, ht']
    exact (inner_phase_mul _ _ _ _).symm
  have he (u) : ‖shiftMomentum j (ξ / u) (y u) - g u‖ ≤ ‖shiftMomentum j (ξ / u) f - f‖ := by
    let r := ξ / u
    have hp := measurePreserving_add_right (momentumMeasure D) (momentumShift j r)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (shiftMomentum j r (y u)) (g u),
      Lp.coeFn_sub (shiftMomentum j r f) f, shiftMomentum_ae j r f, shiftMomentum_ae j r (y u),
      hp.quasiMeasurePreserving.ae (hy u), (hg u).coeFn_toLp] with t ha hb hf hy' hu ht
    change ‖(shiftMomentum j r (y u) - g u) t‖ ≤ ‖(shiftMomentum j r f - f) t‖
    rw [ha, hb, Pi.sub_apply, Pi.sub_apply, hf, hy', hu]
    change ‖φ u t * f (t + momentumShift j r) - (hg u).toLp _ t‖ ≤ _
    rw [ht, ← mul_sub, norm_mul, hφ, one_mul]
  have hn (u) : ‖y u‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hy u] with t ht
    simp [ht, Complex.norm_exp]
  have hz : Tendsto (fun u : ℝ ↦ ⟪shiftMomentum j (ξ / u) (y u), y u⟫_ℂ - ⟪g u, y u⟫_ℂ)
      atTop (𝓝 0) := by
    have hr : Tendsto (fun u : ℝ ↦ ξ / u) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ξ
    have h₁ := (tendsto_shiftMomentum j f).comp hr
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp h₁).mul_const ‖f‖
    rw [zero_mul] at ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun u ↦ ?_) ht)
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (he u) (hn u) (norm_nonneg _) (norm_nonneg _))
  simpa only [sub_add_cancel, zero_add] using hz.add hlim

end LGT

end

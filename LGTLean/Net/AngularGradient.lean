/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AngleConcentration
import LGTLean.Net.HeatBathComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From conditional variances to angular gradients

A single-site weight on the circle, nonincreasing along both semicircles
from a mode, admits a Poincaré inequality independent of its oscillation.
It suffices to integrate the derivative starting at the mode. This includes
all von Mises laws, hence a link coupled to any linear combination of
first harmonics with the other variables frozen.

The form uses one copy of the squared angular derivative per coordinate.
No factor of inverse temperature is included in the definition.
-/

noncomputable section

open MeasureTheory Finset Real

namespace LGT

namespace AngleModel

/-- A weighted bound on an angular increment along a semicircle. -/
theorem segment_bound {f D w : ℝ → ℝ} (hw : Continuous w) (hd : Continuous D)
    (hf : ∀ t, HasDerivAt f (D t) t) (hp : ∀ t, 0 ≤ w t)
    {a b c : ℝ} (ha : -π ≤ a) (hb : b ≤ π) (hab : a ≤ b) (hl : b - a ≤ π)
    (hc : 0 ≤ c) (hm : ∀ t ∈ Set.Icc a b, c ≤ w t) :
    c * (f b - f a) ^ 2 ≤ π * ∫ t in -π..π, w t * D t ^ 2 := by
  let d := f b - f a
  have h₁ : Continuous (fun t ↦ 2 * π * d * D t - d ^ 2) := by fun_prop
  have h₂ : Continuous (fun t ↦ D t ^ 2) := by fun_prop
  have h₃ : Continuous (fun t ↦ w t * D t ^ 2) := by fun_prop
  have hs := intervalIntegral.integral_mono_on (μ := volume) (g := fun t ↦ π ^ 2 * D t ^ 2) hab
    (h₁.intervalIntegrable _ _) ((continuous_const.mul h₂ :
      Continuous (fun t ↦ π ^ 2 * D t ^ 2)).intervalIntegrable _ _)
    (fun t _ ↦ by nlinarith only [sq_nonneg (π * D t - d)])
  rw [intervalIntegral.integral_sub (f := fun t ↦ 2 * π * d * D t)
      ((continuous_const.mul hd).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t) (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hs
  have he : d ^ 2 ≤ π * ∫ t in a..b, D t ^ 2 := by
    apply le_of_mul_le_mul_left _ Real.pi_pos
    change 2 * π * d * d - _ ≤ _ at hs
    linarith only [hs, mul_le_mul_of_nonneg_right hl (sq_nonneg d)]
  have hu := (intervalIntegral.integral_mono_on (μ := volume) (f := fun t ↦ c * D t ^ 2) hab
    ((continuous_const.mul h₂).intervalIntegrable _ _) (h₃.intervalIntegrable _ _)
    (fun t ht ↦ mul_le_mul_of_nonneg_right (hm t ht) (sq_nonneg _))).trans
    (intervalIntegral.integral_mono_interval ha hab hb
      (.of_forall fun t ↦ mul_nonneg (hp t) (sq_nonneg _)) (h₃.intervalIntegrable _ _))
  rw [intervalIntegral.integral_const_mul] at hu
  exact (mul_le_mul_of_nonneg_left he hc).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu Real.pi_pos.le)

/-- Monotonicity on semicircles, with no requirement relating their values. -/
def UnimodalAt (w : Circle → ℝ) (z : Circle) : Prop :=
  ∀ t ∈ Set.Icc (-π) π, ∀ s ∈ Set.uIcc 0 t, w (Circle.exp t * z) ≤ w (Circle.exp s * z)

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Anchoring at the mode avoids the oscillation ratio of the weight. -/
theorem anchored_poincare {f D w : Circle → ℝ} {z : Circle}
    (hw : Continuous w) (hp : ∀ y, 0 ≤ w y) (hm : UnimodalAt w z)
    (hc : Continuous f) (hd : Continuous D)
    (hf : ∀ t, HasDerivAt (fun s ↦ f (Circle.exp s * z)) (D (Circle.exp t * z)) t) :
    (∫ y, w y * (f y - f z) ^ 2 ∂ν) ≤ (2 * π ^ 2) * ∫ y, w y * D y ^ 2 ∂ν := by
  let r (t : ℝ) := Circle.exp t * z
  let g (y : Circle) := w y * (f y - f z) ^ 2
  let q (y : Circle) := w y * D y ^ 2
  have hr : Continuous r := by unfold r; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hq : Continuous q := by unfold q; fun_prop
  have h (t : ℝ) (ht : t ∈ Set.Icc (-π) π) :
      g (r t) ≤ π * ((2 * π) * ∫ y, q y ∂ν) := by
    rw [← integral_circle_angle ν hq z]
    have hu := @segment_bound (fun t ↦ f (r t)) (D ∘ r) (w ∘ r) (hw.comp hr) (hd.comp hr) hf
      (fun s ↦ hp (r s))
    have he : r 0 = z := by simp [r]
    by_cases ha : 0 ≤ t
    · have H := hm t ht
      rw [Set.uIcc_of_le ha] at H
      have h' := hu (neg_nonpos.mpr Real.pi_pos.le) ht.2 ha (by simpa using ht.2) (hp (r t)) H
      simpa only [g, q, Function.comp_apply, he] using h'
    · have hb := lt_of_not_ge ha
      have H := hm t ht
      rw [Set.uIcc_of_ge hb.le] at H
      have h' := hu ht.1 Real.pi_pos.le hb.le (by linarith only [ht.1]) (hp (r t)) H
      rw [sub_sq_comm] at h'
      simpa only [g, q, Function.comp_apply, he] using h'
  have hle := intervalIntegral.integral_mono_on (μ := volume)
    (show -π ≤ π by linarith [Real.pi_pos]) ((hg.comp hr).intervalIntegrable _ _)
    intervalIntegrable_const h
  change (∫ t in -π..π, g (Circle.exp t * z)) ≤ _ at hle
  rw [integral_circle_angle ν hg, intervalIntegral.integral_const, smul_eq_mul,
    show π - -π = 2 * π by ring] at hle
  exact (le_of_mul_le_mul_left hle (by positivity : 0 < 2 * π)).trans (le_of_eq (by
    change π * (2 * π * ∫ y, q y ∂ν) = 2 * π ^ 2 * ∫ y, q y ∂ν
    ring))


/-- Recenter a first harmonic at its mode, including zero amplitude. -/
theorem harmonic_angle (a : ℂ) (t : ℝ) :
    (a * (↑(Circle.exp t * (Circle.exp a.arg)⁻¹) : ℂ)).re = ‖a‖ * Real.cos t := by
  have hu : a * (↑((Circle.exp a.arg)⁻¹) : ℂ) = ↑‖a‖ := by
    have he : (↑‖a‖ : ℂ) * (Circle.exp a.arg : ℂ) = a := by
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    calc
      _ = (↑‖a‖ * (Circle.exp a.arg : ℂ)) * (↑((Circle.exp a.arg)⁻¹) : ℂ) := by rw [he]
      _ = _ := by rw [mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one]
  rw [Circle.coe_mul, mul_comm (Circle.exp t : ℂ), ← mul_assoc, hu,
    Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- A first harmonic selects a mode, even for zero amplitude. -/
theorem unimodal_of_harmonic {w : Circle → ℝ} (a : ℂ)
    (h : ∀ x y : Circle, (a * x).re ≤ (a * y).re → w x ≤ w y) :
    UnimodalAt w (Circle.exp a.arg)⁻¹ := by
  intro t ht s hs
  apply h
  rw [harmonic_angle, harmonic_angle]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rcases le_total 0 t with ht' | ht'
  · rw [Set.uIcc_of_le ht'] at hs
    exact cos_le_cos_of_nonneg_of_le_pi hs.1 ht.2 hs.2
  · rw [Set.uIcc_of_ge ht'] at hs
    rw [← cos_neg t, ← cos_neg s]
    exact cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr hs.2)
      (neg_le.mpr ht.1) (neg_le_neg hs.1)

end AngleModel


variable {E : Type*} [DecidableEq E]

/-- Continuous partial derivatives for the standard angular parametrization. -/
def HasAngularGradient (f : C(E → Circle, ℝ)) (D : E → C(E → Circle, ℝ)) : Prop :=
  ∀ e x, HasDerivAt (fun t : ℝ ↦ f (Function.update x e (Circle.exp t * x e))) (D e x) 0

variable {f : C(E → Circle, ℝ)} {D : E → C(E → Circle, ℝ)}

theorem HasAngularGradient.along (h : HasAngularGradient f D)
    (e : E) (x : E → Circle) (z : Circle) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (Function.update x e (Circle.exp s * z)))
      (D e (Function.update x e (Circle.exp t * z))) t := by
  let y := Function.update x e (Circle.exp t * z)
  have hd : HasDerivAt (fun s : ℝ ↦ f (Function.update y e (Circle.exp s * y e)))
      (D e y) (t + -t) := by rw [add_neg_cancel]; exact h e y
  simpa only [y, Function.update_self, Function.update_idem, ← mul_assoc, ← Circle.exp_add,
    add_assoc, neg_add_cancel, add_zero] using hd.comp_add_const t (-t)

namespace HeatBath.Weight

variable [Fintype E] (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (W : Weight E Circle)

/-- Unimodal conditional laws allow transfer with a universal constant. -/
theorem energy_le_of_unimodal (e : E)
    (hm : ∀ x, ∃ z, AngleModel.UnimodalAt (fun y ↦ W.val (Function.update x e y)) z)
    (h : HasAngularGradient f D) :
    W.energy (fun _ ↦ ν) {e} f ≤ (2 * π ^ 2) * W.sq (fun _ ↦ ν) (D e) := by
  apply energy_le_sq_of_oneSite
  intro x
  obtain ⟨z, hz⟩ := hm x
  have hc : Continuous (fun t ↦ Function.update x e t) :=
    continuous_const.update e continuous_id
  exact ⟨f (Function.update x e z), AngleModel.anchored_poincare ν
    (W.val.continuous.comp hc) (fun y ↦ (W.pos _).le) hz
    (f.continuous.comp hc) ((D e).continuous.comp hc) (h.along e x z)⟩


/-- Admissible rates for the gradient Poincaré inequality on the chosen
test class. Both the variance and the gradient form use the same
unnormalized Gibbs measure. -/
def gradientRates (S : Set C(E → Circle, ℝ)) : Set ℝ :=
  {δ | ∀ f ∈ S, ∀ D, HasAngularGradient f D →
    δ * W.energy (fun _ ↦ ν) univ f ≤ ∑ e, W.sq (fun _ ↦ ν) (D e)}

/-- Variational gap on functions with continuous angular partial derivatives,
optionally restricted to a symmetry sector by the test set `S`. -/
def gradientGap (S : Set C(E → Circle, ℝ)) : ℝ := sSup (W.gradientRates ν S)

omit [ν.IsHaarMeasure] in
/-- A test of positive variance ensures that the optimal rate is finite
and that the inequality holds at this rate. No minimizer is assumed. -/
theorem gradientGap_spec {S : Set C(E → Circle, ℝ)} (hf : f ∈ S)
    (hd : HasAngularGradient f D) (hv : 0 < W.energy (fun _ ↦ ν) univ f) :
    IsGreatest (W.gradientRates ν S) (W.gradientGap ν S) := by
  let μ := fun _ : E ↦ ν
  have h₀ : 0 ∈ W.gradientRates ν S := fun g _ J _ ↦ by
    rw [zero_mul]
    exact sum_nonneg fun e _ ↦ W.sq_nonneg _ _
  have hb : BddAbove (W.gradientRates ν S) :=
    ⟨(∑ e, W.sq μ (D e)) / W.energy μ univ f, fun _ h ↦
      (le_div_iff₀ hv).mpr (h f hf D hd)⟩
  refine ⟨?_, fun _ h ↦ le_csSup hb h⟩
  intro g hg J hj
  rcases (W.energy_nonneg μ univ g).eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact sum_nonneg fun e _ ↦ W.sq_nonneg _ _
  apply (le_div_iff₀ he).mp
  exact csSup_le ⟨0, h₀⟩ (fun _ h ↦ (le_div_iff₀ he).mpr (h g hg J hj))

end HeatBath.Weight

end LGT

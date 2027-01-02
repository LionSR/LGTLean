/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AngularGradient
import LGTLean.Net.ChainEntropy
import LGTLean.Net.HeatBathRates
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform logarithmic Sobolev inequality for a circular first harmonic

The von Mises weight `w(t) = c exp(κ cos t)` has an anchored Poincaré
constant of order `1 / (1 + κ)`. On a semicircle, put `m = √(1 + κ)`.
A bounded positive function `h` satisfies `-(h w)' ≥ (m/4) w`. Away from
the endpoints this comes from the logarithmic derivative of `w`. Two
exponentials handle the endpoint layers of width `1/m`.

For the entropy estimate, compare the squared function to its value at
the mode plus the mean squared derivative divided by `1 + κ`. The logarithm
of their ratio costs at most order `1 + κ`, which cancels the gain above.
The estimates include zero amplitude and do not require normalization.
-/

noncomputable section

open MeasureTheory Real

namespace LGT.AngleModel

namespace VonMises

private def multiplier (m t : ℝ) : ℝ :=
  2 + (π - t) + Real.exp (-(m * t)) - Real.exp (-(m * (π - t)))

private def slope (m t : ℝ) : ℝ :=
  1 + m * Real.exp (-(m * t)) + m * Real.exp (-(m * (π - t)))

private theorem derivative (m t : ℝ) :
    HasDerivAt (multiplier m) (-slope m t) t := by
  have h := (hasDerivAt_id' t).const_sub π
  have hd := (((h.const_add 2).add ((hasDerivAt_id' t).const_mul m).neg.exp).sub
    (h.const_mul m).neg.exp)
  exact hd.congr_deriv (by simp only [slope, Pi.neg_apply]; ring)

private theorem range {m t : ℝ} (hm : 0 ≤ m) (ht : t ∈ Set.Icc 0 π) :
    1 ≤ multiplier m t ∧ multiplier m t ≤ 7 := by
  have hl := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm ht.1))
  have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm (sub_nonneg.mpr ht.2)))
  unfold multiplier
  constructor
  · linarith [Real.exp_pos (-(m * t)), ht.2]
  · linarith [Real.exp_pos (-(m * (π - t))), ht.1, Real.pi_lt_four]

private theorem interior {m t : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t) (hu : t ≤ π / 2)
    (h : 1 / 2 ≤ m * t) : 1 ≤ 4 * (m * Real.sin t) := by
  have hm' := zero_le_one.trans hm
  have ha : π / 4 ≤ 2 * (m * t) := by linarith only [Real.pi_lt_four, h]
  have hb : 1 / 4 ≤ m * (2 / π * t) := by
    field_simp
    linarith only [ha]
  linarith only [hb, mul_le_mul_of_nonneg_left (Real.mul_le_sin ht hu) hm']

private theorem drift {κ m t : ℝ} (hκ : 0 ≤ κ) (hm : 1 ≤ m) (hm2 : m ^ 2 = 1 + κ)
    (ht : t ∈ Set.Icc 0 π) :
    m ≤ 4 * (slope m t + κ * Real.sin t * multiplier m t) := by
  have hm' := zero_le_one.trans hm
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have hl := le_mul_of_one_le_right (mul_nonneg hκ hs) (range hm' ht).1
  have ha := mul_nonneg hm' (Real.exp_pos (-(m * t))).le
  have hb := mul_nonneg hm' (Real.exp_pos (-(m * (π - t)))).le
  unfold slope
  by_cases h : m * t ≤ 1 / 2
  · have h' : 1 / 2 ≤ Real.exp (-(m * t)) := by linarith [Real.add_one_le_exp (-(m * t))]
    linarith only [mul_le_mul_of_nonneg_left h' hm', hb, hl, mul_nonneg hκ hs, hm]
  by_cases h' : m * (π - t) ≤ 1 / 2
  · have h'' : 1 / 2 ≤ Real.exp (-(m * (π - t))) := by
      linarith [Real.add_one_le_exp (-(m * (π - t)))]
    linarith only [mul_le_mul_of_nonneg_left h'' hm', ha, hl, mul_nonneg hκ hs, hm]
  have hi : 1 ≤ 4 * (m * Real.sin t) := by
    rcases le_total t (π / 2) with hu | hu
    · exact interior hm ht.1 hu (le_of_not_ge h)
    · simpa only [Real.sin_pi_sub] using
        interior hm (sub_nonneg.mpr ht.2) (by linarith) (le_of_not_ge h')
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm)
  linarith only [hm2, mul_le_mul_of_nonneg_left hi hκ, hm,
    mul_le_mul_of_nonneg_left hl hm', mul_nonneg hm' ha, mul_nonneg hm' hb]

private theorem estimate {κ m t g d : ℝ} (hκ : 0 ≤ κ) (hm : 1 ≤ m)
    (hm2 : m ^ 2 = 1 + κ) (ht : t ∈ Set.Icc 0 π) :
    8 * m * (-(slope m t + κ * Real.sin t * multiplier m t) * g ^ 2
      + 2 * multiplier m t * g * d) + (1 + κ) * g ^ 2 ≤ 3136 * d ^ 2 := by
  have hm' := zero_le_one.trans hm
  obtain ⟨hl, hu⟩ := range hm' ht
  have h : multiplier m t ^ 2 ≤ 49 := by nlinarith only [hl, hu]
  have h' := mul_le_mul_of_nonneg_right (drift hκ hm hm2 ht) (mul_nonneg hm' (sq_nonneg g))
  linarith only [congrArg (· * g ^ 2) hm2, h', sq_nonneg (m * g - 8 * multiplier m t * d),
    mul_le_mul_of_nonneg_right h (sq_nonneg d)]

private theorem semicircle {κ c : ℝ} {f D w : ℝ → ℝ} (hκ : 0 ≤ κ)
    (hw : ∀ t, w t = Real.exp (c + κ * Real.cos t)) (hd : Continuous D)
    (hf : ∀ t, HasDerivAt f (D t) t) :
    (1 + κ) * (∫ t in 0..π, w t * (f t - f 0) ^ 2) ≤
      3136 * ∫ t in 0..π, w t * D t ^ 2 := by
  let m := Real.sqrt (1 + κ)
  have hm : 1 ≤ m := Real.one_le_sqrt.mpr (by linarith)
  have hm2 : m ^ 2 = 1 + κ := Real.sq_sqrt (by positivity)
  let g (t : ℝ) := f t - f 0
  let H (t : ℝ) := w t * multiplier m t * g t ^ 2
  let J (t : ℝ) := w t * (-(slope m t + κ * Real.sin t * multiplier m t) * g t ^ 2
    + 2 * multiplier m t * g t * D t)
  have hp (t : ℝ) : 0 ≤ w t := (hw t).symm ▸ (Real.exp_pos _).le
  have hw' (t : ℝ) : HasDerivAt w (w t * (κ * -Real.sin t)) t := by
    rw [show w = _ from funext hw]
    exact (((Real.hasDerivAt_cos t).const_mul κ).const_add c).exp
  have hH (t : ℝ) : HasDerivAt H (J t) t := by
    refine (((hw' t).mul (derivative m t)).mul (((hf t).sub_const (f 0)).pow 2)).congr_deriv ?_
    dsimp [J, g]
    ring
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw' t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t ↦
    ((hf t).sub_const (f 0)).continuousAt
  have hj : Continuous J := by unfold J slope multiplier; fun_prop
  have ha : Continuous (fun t ↦ (1 + κ) * (w t * g t ^ 2)) := by fun_prop
  have hb : Continuous (fun t ↦ 3136 * (w t * D t ^ 2)) := by fun_prop
  have hc : Continuous (fun t ↦ 8 * m * J t) := by fun_prop
  have hle := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    ((hc.add ha).intervalIntegrable _ _) (hb.intervalIntegrable _ _) (fun t ht ↦ by
      have h := mul_le_mul_of_nonneg_left (estimate (g := g t) (d := D t) hκ hm hm2 ht) (hp t)
      dsimp [J]
      linarith only [h])
  simp only [Pi.add_apply] at hle
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (ha.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hH t)
      (hj.intervalIntegrable _ _)] at hle
  have hpos : 0 ≤ H π - H 0 := by
    rw [show H 0 = 0 by simp [H, g], sub_zero]
    exact mul_nonneg (mul_nonneg (hp π)
      (zero_le_one.trans (range (zero_le_one.trans hm) ⟨Real.pi_pos.le, le_rfl⟩).1))
      (sq_nonneg _)
  exact (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hm))
    hpos)).trans hle

variable {κ c : ℝ} {f D w : ℝ → ℝ}

/-- The two semicircles share the same anchor. -/
theorem anchored_poincare (hκ : 0 ≤ κ) (hw : ∀ t, w t = Real.exp (c + κ * Real.cos t))
    (hd : Continuous D) (hf : ∀ t, HasDerivAt f (D t) t) :
    (1 + κ) * (∫ t in -π..π, w t * (f t - f 0) ^ 2) ≤
      3136 * ∫ t in -π..π, w t * D t ^ 2 := by
  have hwc : Continuous w := by rw [show w = _ from funext hw]; fun_prop
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have ha : Continuous (fun t ↦ w t * (f t - f 0) ^ 2) := by fun_prop
  have hb : Continuous (fun t ↦ w t * D t ^ 2) := by fun_prop
  have h₁ := semicircle hκ hw hd hf
  have h₂ := semicircle (w := fun t ↦ w (-t)) (f := fun t ↦ f (-t)) (D := fun t ↦ -D (-t))
    (c := c) hκ (by intro t; rw [hw, Real.cos_neg]) (by fun_prop)
    (fun t ↦ ((hf (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by simp))
  simp only [neg_zero, neg_sq] at h₂
  rw [intervalIntegral.integral_comp_neg (fun t ↦ w t * (f t - f 0) ^ 2),
    intervalIntegral.integral_comp_neg (fun t ↦ w t * D t ^ 2), neg_zero] at h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (ha.intervalIntegrable _ 0) (ha.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hb.intervalIntegrable _ 0) (hb.intervalIntegrable _ _), mul_add, mul_add]
  exact add_le_add h₂ h₁

open HeatBath

private theorem entropy_point {x y ε d : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hd : 0 ≤ d)
    (h : (x - y) ^ 2 ≤ π * Real.exp (2 * κ) * (1 + κ) * d) :
    divergence (x ^ 2 + ε) (y ^ 2 + ε + d) ≤ 40 * (1 + κ) * ((x - y) ^ 2 + d) := by
  let r := 3 * Real.exp (2 * κ)
  have he : 1 ≤ Real.exp (2 * κ) := Real.one_le_exp_iff.mpr (by positivity)
  have hr : 1 ≤ r := by unfold r; linarith
  have hr' : 2 * π * Real.exp (2 * κ) * (1 + κ) ≤ r ^ 2 := by
    have h' : 1 + κ ≤ Real.exp (2 * κ) := by linarith [Real.add_one_le_exp (2 * κ)]
    calc
      _ ≤ 9 * Real.exp (2 * κ) * Real.exp (2 * κ) := by
        gcongr
        linarith [Real.pi_lt_four]
      _ = _ := by unfold r; ring
  have hr'' : 2 ≤ r ^ 2 := by unfold r; nlinarith
  have hxy : x ^ 2 + ε ≤ r ^ 2 * (y ^ 2 + ε + d) := by
    linarith only [h, mul_le_mul_of_nonneg_right hr' hd,
      mul_le_mul_of_nonneg_right hr'' (by positivity : 0 ≤ y ^ 2 + ε),
      sq_nonneg (x - 2 * y), hε]
  have hx : 0 < x ^ 2 + ε := by positivity
  have hy : 0 < y ^ 2 + ε + d := by positivity
  have h' := divergence.truncated_triangle hx hx hy hr hxy
  rw [show divergence (x ^ 2 + ε) (x ^ 2 + ε) = 0 by simp [divergence], mul_zero,
    zero_add] at h'
  refine h'.trans (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity))
  · unfold r
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    linarith only [hκ, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  · have ha : x * y + ε ≤ Real.sqrt (x ^ 2 + ε) * Real.sqrt (y ^ 2 + ε + d) := by
      rw [← Real.sqrt_mul hx.le]
      refine le_trans (le_abs_self _) ?_
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by
        linarith only [mul_nonneg hε.le (sq_nonneg (x - y)), mul_nonneg hx.le hd])
    rw [sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
    linarith only [ha]

private theorem increment (hκ : 0 ≤ κ) (hw : ∀ t, w t = Real.exp (c + κ * Real.cos t))
    (hd : Continuous D) (hf : ∀ t, HasDerivAt f (D t) t)
    {d : ℝ} (he : Real.exp (c + κ) * (1 + κ) * d = ∫ t in -π..π, w t * D t ^ 2)
    {t : ℝ} (ht : t ∈ Set.Icc (-π) π) :
    (f t - f 0) ^ 2 ≤ π * Real.exp (2 * κ) * (1 + κ) * d := by
  have hwc : Continuous w := by rw [show w = _ from funext hw]; fun_prop
  have hl (s : ℝ) : Real.exp (c - κ) ≤ w s := by
    rw [hw, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos s) hκ]
  have hu {a b : ℝ} := segment_bound hwc hd hf (fun s ↦ (Real.exp_pos _).le.trans (hl s))
    (a := a) (b := b) (c := Real.exp (c - κ))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (c - κ))
  rw [show Real.exp (c - κ) * (π * Real.exp (2 * κ) * (1 + κ) * d) =
      π * (Real.exp (c + κ) * (1 + κ) * d) by
    rw [show c + κ = c - κ + 2 * κ by ring, Real.exp_add]; ring, he]
  rcases le_total 0 t with h | h
  · exact hu (neg_nonpos.mpr Real.pi_pos.le) ht.2 h (by simpa using ht.2)
      (Real.exp_pos _).le (fun s _ ↦ hl s)
  · rw [sub_sq_comm]
    exact hu ht.1 Real.pi_pos.le h (by linarith only [ht.1]) (Real.exp_pos _).le (fun s _ ↦ hl s)

/-- An entropy comparison with universal constant for arbitrary amplitudes.
The optimal choice of `a` can only reduce the left side. -/
theorem entropy (hκ : 0 ≤ κ) (hw : ∀ t, w t = Real.exp (c + κ * Real.cos t))
    (hd : Continuous D) (hf : ∀ t, HasDerivAt f (D t) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ (∫ t in -π..π, w t * divergence (f t ^ 2 + ε) a) ≤
      125760 * ∫ t in -π..π, w t * D t ^ 2 := by
  let Q := ∫ t in -π..π, w t * D t ^ 2
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have hp (t : ℝ) : 0 ≤ w t := (hw t).symm ▸ (Real.exp_pos _).le
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg hπ fun t _ ↦
    mul_nonneg (hp t) (sq_nonneg _)
  let d := Q / (Real.exp (c + κ) * (1 + κ))
  have he : Real.exp (c + κ) * (1 + κ) * d = Q := mul_div_cancel₀ _ (by positivity)
  have hd' : 0 ≤ d := by unfold d; positivity
  let a := f 0 ^ 2 + ε + d
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, ha, ?_⟩
  have hwc : Continuous w := by rw [show w = _ from funext hw]; fun_prop
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have h₁ : Continuous (fun t ↦ w t * divergence (f t ^ 2 + ε) a) := by
    have hh : Continuous (fun t ↦ Real.log (f t ^ 2 + ε)) :=
      Continuous.log (by fun_prop) (fun _ ↦ by positivity)
    unfold divergence
    fun_prop
  have h₂ : Continuous (fun t ↦ 40 * (1 + κ) * (w t * (f t - f 0) ^ 2)) := by fun_prop
  have hle := intervalIntegral.integral_mono_on (μ := volume) hπ (h₁.intervalIntegrable _ _)
    ((h₂.add (continuous_const (y := 40 * Q))).intervalIntegrable _ _) (fun t ht ↦ by
      have h := mul_le_mul_of_nonneg_left
        (entropy_point hκ hε hd' (increment hκ hw hd hf he ht)) (hp t)
      have ht' : w t ≤ Real.exp (c + κ) := by
        rw [hw, Real.exp_le_exp]
        exact add_le_add le_rfl (mul_le_of_le_one_right hκ (Real.cos_le_one _))
      have ht'' := mul_le_mul_of_nonneg_right ht' (mul_nonneg (by positivity : 0 ≤ 1 + κ) hd')
      dsimp [a]
      linarith only [h, ht'', he])
  simp only [Pi.add_apply] at hle
  rw [intervalIntegral.integral_add (h₂.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
  refine hle.trans ?_
  have h := anchored_poincare hκ hw hd hf
  change _ ≤ 125760 * Q
  linarith only [show (1 + κ) * (∫ t in -π..π, w t * (f t - f 0) ^ 2) ≤ 3136 * Q from h,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le hQ]

/-- The comparison in Haar coordinates centered at an arbitrary mode. -/
theorem entropy_circle (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {w f D : Circle → ℝ} {a : ℂ} (hw : Continuous w) (hc : Continuous f) (hd : Continuous D)
    (ha : ∀ y : Circle, w y = Real.exp (c + (a * y).re))
    (hf : ∀ t, HasDerivAt (fun s ↦ f (Circle.exp s * (Circle.exp a.arg)⁻¹))
      (D (Circle.exp t * (Circle.exp a.arg)⁻¹)) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ (∫ y, w y * divergence (f y ^ 2 + ε) b ∂ν) ≤
      125760 * ∫ y, w y * D y ^ 2 ∂ν := by
  let z := (Circle.exp a.arg)⁻¹
  let r (t : ℝ) := Circle.exp t * z
  have hr : Continuous r := by unfold r; fun_prop
  have he (t : ℝ) : w (r t) = Real.exp (c + ‖a‖ * Real.cos t) := by
    unfold r z
    rw [ha, harmonic_angle]
  obtain ⟨b, hb, he'⟩ := entropy (f := f ∘ r) (D := D ∘ r) (w := w ∘ r)
    (norm_nonneg _) he (hd.comp hr) hf hε
  refine ⟨b, hb, ?_⟩
  have hu : Continuous fun y ↦ w y * divergence (f y ^ 2 + ε) b := by
    have hh : Continuous (fun y ↦ Real.log (f y ^ 2 + ε)) :=
      Continuous.log (by fun_prop) (fun _ ↦ by positivity)
    unfold divergence
    fun_prop
  have hq : Continuous fun y ↦ w y * D y ^ 2 := by fun_prop
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * π)
  rw [mul_left_comm _ 125760, ← integral_circle_angle ν hu z, ← integral_circle_angle ν hq z]
  exact he'

end VonMises

end LGT.AngleModel

namespace LGT.HeatBath.Weight

variable {E : Type*} [Fintype E] [DecidableEq E] (ν : Measure Circle) [ν.IsHaarMeasure]
  [IsProbabilityMeasure ν] (W : Weight E Circle)
  {f : C(E → Circle, ℝ)} {D : E → C(E → Circle, ℝ)}

/-- Conditional log-Sobolev inequality for every circular first harmonic.
The amplitude and the phase may vary with the exterior. -/
theorem entropyOf_le_of_harmonic (e : E)
    (hw : ∀ x, ∃ (c : ℝ) (a : ℂ), ∀ y : Circle, W.val (Function.update x e y) =
      Real.exp (c + (a * y).re)) (h : HasAngularGradient f D) :
    W.entropyOf (fun _ ↦ ν) {e} (f ^ 2) ≤ 125760 * W.sq (fun _ ↦ ν) (D e) := by
  refine entropyOf_le_sq_of_oneSite (fun _ ↦ ν) (e := e) (W := W) (f := f ^ 2)
    (g := D e) (fun x ↦ _root_.sq_nonneg (f x)) ?_
  intro ε hε x
  obtain ⟨c, a, ha⟩ := hw x
  have hu : Continuous fun y ↦ Function.update x e y := continuous_const.update e continuous_id
  exact AngleModel.VonMises.entropy_circle ν (W.val.continuous.comp hu) (f.continuous.comp hu)
    ((D e).continuous.comp hu) ha (h.along e x (Circle.exp a.arg)⁻¹) hε

end LGT.HeatBath.Weight

namespace LGT.HeatBath.Weight

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E] (ν : Measure Circle)
  [IsProbabilityMeasure ν] (W : Weight E Circle)

/-- Rates in the convention `ρ Ent(f²) ≤ ∑ E[(∂ᵢ f)²]` for a test class `S`. -/
def gradientEntropyRates (S : Set C(E → Circle, ℝ)) : Set ℝ :=
  {ρ | ∀ f ∈ S, ∀ D, HasAngularGradient f D →
    ρ * W.entropyOf (fun _ ↦ ν) univ (f ^ 2) ≤ ∑ e, W.sq (fun _ ↦ ν) (D e)}

/-- Best log-Sobolev rate for the angular-gradient form. -/
def gradientEntropyRate (S : Set C(E → Circle, ℝ)) : ℝ :=
  sSup (W.gradientEntropyRates ν S)

variable {ν W} {S : Set C(E → Circle, ℝ)}

/-- Any admissible log-Sobolev rate gives twice that Poincaré rate,
including in a symmetry sector closed under addition of constants. -/
theorem gradientRates_of_entropy (hs : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S)
    {ρ : ℝ} (h : ρ ∈ W.gradientEntropyRates ν S) : 2 * ρ ∈ W.gradientRates ν S := by
  intro f hf D hd
  rcases le_total 0 ρ with hρ | hρ
  · exact energy_le_of_entropyOf_add f hρ (fun c ↦ h _ (hs _ hf c) D
      (fun e x ↦ (hd e x).const_add c))
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hρ)
      (W.energy_nonneg _ _ _)).trans (sum_nonneg fun _ _ ↦ W.sq_nonneg _ _)

/-- The best rate satisfies the inequality and is at most half the gap.
No extremizing function is assumed. -/
theorem gradientEntropyRate_spec (hs : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S)
    (hg : IsGreatest (W.gradientRates ν S) (W.gradientGap ν S)) :
    IsGreatest (W.gradientEntropyRates ν S) (W.gradientEntropyRate ν S) ∧
    2 * W.gradientEntropyRate ν S ≤ W.gradientGap ν S := by
  have h₀ : 0 ∈ W.gradientEntropyRates ν S := fun _ _ _ _ ↦ by
    rw [zero_mul]
    exact sum_nonneg fun _ _ ↦ W.sq_nonneg _ _
  have hb : BddAbove (W.gradientEntropyRates ν S) :=
    ⟨W.gradientGap ν S / 2, fun ρ h ↦ by linarith only [hg.2 (gradientRates_of_entropy hs h)]⟩
  have hm : W.gradientEntropyRate ν S ∈ W.gradientEntropyRates ν S := by
    intro f hf D hd
    have hc := csSup_mem_closure (s := W.gradientEntropyRates ν S) ⟨_, h₀⟩ hb
    exact (isClosed_le (continuous_id.mul_const (W.entropyOf (fun _ ↦ ν) univ (f ^ 2)))
      (continuous_const (y := ∑ e, W.sq (fun _ ↦ ν) (D e)))).closure_subset_iff.mpr
      (fun ρ (h : ρ ∈ W.gradientEntropyRates ν S) ↦ h _ hf _ hd) hc
  exact ⟨⟨hm, fun _ h ↦ le_csSup hb h⟩, hg.2 (gradientRates_of_entropy hs hm)⟩

end LGT.HeatBath.Weight

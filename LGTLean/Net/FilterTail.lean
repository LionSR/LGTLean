/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Spectral.Filter.FilterLocality

/-!
# The tail of the filter

Let `f` be the kernel `SpectralFilter.spectralKernel` of QICLean. If a quantity `φ(t)` is at most
`min {2, C e^{v|t| - c l}}`, as the part of an evolved local operator outside a ball of radius `l`,
then `∫ |f(t)| φ(t) dt` is at most `C' e^{-c' l^α}`
(`SpectralFilter.integral_abs_spectralKernel_mul_le`), with the constants of QICLean. This is the
estimate in the proof of `SpectralFilter.norm_filterIntegral_sub_map_le_filterLocalityConst_mul`,
without matrices.

This file mentions no gauge theory and belongs in QICLean.
-/

open MeasureTheory

noncomputable section

namespace SpectralFilter

/-- The bound `min {2, C e^{v|t| - c l}}` is integrable against the filter. -/
theorem integrable_abs_spectralKernel_mul_min {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
    {C : ℝ} (hC : 0 ≤ C) (v c l : ℝ) :
    Integrable fun t ↦ |spectralKernel p s t| * min 2 (C * Real.exp (v * |t| - c * l)) := by
  have hk := continuous_spectralKernel hp hs
  refine ((integrable_spectralKernel hp hs).abs.mul_const 2).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)

/-- **The tail of the filter**: `∫ |f(t)| min {2, C e^{v|t| - c l}} dt ≤ C' e^{-c' l^α}`. -/
theorem integral_abs_spectralKernel_mul_le {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
    {C v c l : ℝ} (hC : 0 ≤ C) (hv : 0 < v) (hc : 0 < c) (hl : 0 ≤ l) :
    ∫ t, |spectralKernel p s t| * min 2 (C * Real.exp (v * |t| - c * l)) ≤
      filterLocalityConst p s C c *
        Real.exp (-(filterLocalityRate p s v c * l ^ kernelExponent p)) := by
  have htail := abs_spectralKernel_le_kernelTailConst hp hs
  set K₀ := kernelTailConst p s
  have hK₀ : 0 < K₀ := kernelTailConst_pos hs
  set cf := kernelDecayRate p s
  have hcf : 0 < cf := kernelDecayRate_pos hp hs
  set α := kernelExponent p
  have hα : 0 < α := kernelExponent_pos hp
  have hα1 : α ≤ 1 := kernelExponent_le_one p
  set T := c * l / (2 * v) with hTdef
  have hT : 0 ≤ T := by positivity
  set ε := Real.exp (-(cf / 2 * T ^ α)) with hε
  set g : ℝ → ℝ := fun t ↦ C * Real.exp (-(c * l / 2)) * |spectralKernel p s t| +
    2 * K₀ * ε * (1 / (1 + |t|) ^ 2) with hg
  have hpt : ∀ t, |spectralKernel p s t| * min 2 (C * Real.exp (v * |t| - c * l)) ≤ g t := by
    intro t
    have hf0 := abs_nonneg (spectralKernel p s t)
    rcases le_or_gt |t| T with ht | ht
    · have hmin : min 2 (C * Real.exp (v * |t| - c * l)) ≤ C * Real.exp (-(c * l / 2)) := by
        refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
        have h1 : v * |t| ≤ v * T := mul_le_mul_of_nonneg_left ht hv.le
        have hvT : v * T = c * l / 2 := by rw [hTdef]; field_simp
        linarith
      have h2 : 0 ≤ 2 * K₀ * ε * (1 / (1 + |t|) ^ 2) := by positivity
      have h3 := mul_le_mul_of_nonneg_left hmin hf0
      simp only [hg]
      linarith
    · have hft := htail t T hT ht.le
      have h3 : |spectralKernel p s t| * min 2 (C * Real.exp (v * |t| - c * l)) ≤
          (K₀ / (1 + |t|) ^ 2 * ε) * 2 :=
        mul_le_mul hft (min_le_left _ _) (by positivity) (by positivity)
      have h2 : 0 ≤ C * Real.exp (-(c * l / 2)) * |spectralKernel p s t| := by positivity
      have he : K₀ / (1 + |t|) ^ 2 * ε * 2 = 2 * K₀ * ε * (1 / (1 + |t|) ^ 2) := by ring
      simp only [hg]
      linarith
  have hgint : Integrable g := ((integrable_spectralKernel hp hs).abs.const_mul _).add
    (integrable_inv_one_add_abs_sq.const_mul _)
  have hmain : ∫ t, |spectralKernel p s t| * min 2 (C * Real.exp (v * |t| - c * l)) ≤
      C * Real.exp (-(c * l / 2)) * filterL1 p s + filterTailConst p s * ε := by
    refine (integral_mono (integrable_abs_spectralKernel_mul_min hp hs hC v c l) hgint
      hpt).trans_eq ?_
    simp only [hg]
    rw [integral_add ((integrable_spectralKernel hp hs).abs.const_mul _)
      (integrable_inv_one_add_abs_sq.const_mul _), integral_const_mul, integral_const_mul]
    simp only [filterL1, filterTailConst]
    ring
  -- the two exponentials
  refine hmain.trans ?_
  rw [filterLocalityConst, filterLocalityRate]
  set c₂ := min (c / 2) (cf / 2 * (c / (2 * v)) ^ α)
  have hl' : 0 ≤ l ^ α := Real.rpow_nonneg hl _
  have e1 : Real.exp (-(c * l / 2)) ≤ Real.exp (c / 2) * Real.exp (-(c₂ * l ^ α)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ((neg_mul_le_sub_mul_rpow hc.le hl hα hα1).trans ?_)
    have h1 : c₂ * l ^ α ≤ c / 2 * l ^ α := mul_le_mul_of_nonneg_right (min_le_left _ _) hl'
    linarith
  have e2 : ε ≤ Real.exp (-(c₂ * l ^ α)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [hTdef, show c * l / (2 * v) = c / (2 * v) * l by ring,
      Real.mul_rpow (by positivity) hl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hl'
  have hf1 := filterL1_nonneg p s
  have hf2 := filterTailConst_nonneg p hs
  calc C * Real.exp (-(c * l / 2)) * filterL1 p s + filterTailConst p s * ε
      ≤ C * (Real.exp (c / 2) * Real.exp (-(c₂ * l ^ α))) * filterL1 p s +
          filterTailConst p s * Real.exp (-(c₂ * l ^ α)) := by gcongr
    _ = _ := by ring

end SpectralFilter

end

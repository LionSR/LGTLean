/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A Poincaré inequality on balls

Let `E` be a real normed space of finite dimension `D` with a Haar measure `μ`, `φ : E → ℝ` a `C¹`
function and `k ≥ 0` a continuous function with `(Dφ(z) w)² ≤ ‖w‖² k(z)` for all `z` and `w`. Then,
for every closed ball `B` of radius `r`,

`∫_B ∫_B (φ x - φ y)² ≤ 2 ^ D (2 r)² μ(B) ∫_B k`.

The constant is not optimal. The increment `φ x - φ y` is the integral of the derivative along the
segment from `y` to `x`. On the half of the segment that is closer to `x`, the map
`x ↦ y + s (x - y)`, `1/2 ≤ s ≤ 1`, maps the ball into itself and changes volumes by at most the
factor `2 ^ D`; the other half is the same with `x` and `y` exchanged.

## Main results

* `Laplace.sq_sub_le_integral`: the bound for the increment along a segment.
* `Laplace.integral_sq_sub_le`: the inequality above.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(∫₀¹ h)² ≤ ∫₀¹ h²` for a continuous function `h`. -/
theorem sq_intervalIntegral_le {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ s in (0 : ℝ)..1, h s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, h s ^ 2 := by
  set I := ∫ s in (0 : ℝ)..1, h s with hI
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, (h s - I) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
  have h2 : ∫ s in (0 : ℝ)..1, (h s - I) ^ 2 =
      (∫ s in (0 : ℝ)..1, h s ^ 2) - 2 * I * I + I ^ 2 := by
    have e1 : ∀ s, (h s - I) ^ 2 = h s ^ 2 - 2 * I * h s + I ^ 2 := fun s ↦ by ring
    simp only [e1]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, ← hI]
    · simp
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h2] at h1
  nlinarith

/-- If `(Dφ(z) w)² ≤ ‖w‖² k(z)` for all `z, w`, then
`(φ x - φ y)² ≤ ‖x - y‖² ∫₀¹ k (y + s (x - y)) ds`. -/
theorem sq_sub_le_integral {φ k : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hk : Continuous k)
    (hb : ∀ z w, fderiv ℝ φ z w ^ 2 ≤ ‖w‖ ^ 2 * k z) (x y : E) :
    (φ x - φ y) ^ 2 ≤ ‖x - y‖ ^ 2 * ∫ s in (0 : ℝ)..1, k (y + s • (x - y)) := by
  have hl : Continuous fun s : ℝ ↦ y + s • (x - y) := by fun_prop
  have hc : Continuous fun s : ℝ ↦ fderiv ℝ φ (y + s • (x - y)) (x - y) :=
    ((hφ.continuous_fderiv one_ne_zero).comp hl).clm_apply continuous_const
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ φ (y + s • (x - y)))
      (fderiv ℝ φ (y + s • (x - y)) (x - y)) s := fun s ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) s := by
      have h := ((hasDerivAt_id s).smul_const (x - y)).const_add y
      rwa [one_smul] at h
    exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ ↦ hd s)
    (hc.intervalIntegrable _ _)
  rw [one_smul, zero_smul, add_zero, add_sub_cancel] at h1
  rw [← h1, ← intervalIntegral.integral_const_mul]
  refine (sq_intervalIntegral_le hc).trans
    (intervalIntegral.integral_mono_on zero_le_one ((hc.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (hk.comp hl)).intervalIntegrable _ _) fun s _ ↦ hb _ _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- Let `k ≥ 0` be continuous, `B` a closed ball, `y ∈ B` and `1/2 ≤ s ≤ 1`. Then
`∫_B k (y + s (x - y)) dx ≤ 2 ^ D ∫_B k`, where `D` is the dimension. -/
theorem setIntegral_contract_le {k : E → ℝ} (hk : Continuous k) (hk0 : ∀ z, 0 ≤ k z) (x₀ : E)
    (r : ℝ) {y : E} (hy : y ∈ Metric.closedBall x₀ r) {s : ℝ} (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) :
    ∫ x in Metric.closedBall x₀ r, k (y + s • (x - y)) ∂μ ≤
      2 ^ Module.finrank ℝ E * ∫ z in Metric.closedBall x₀ r, k z ∂μ := by
  set B := Metric.closedBall x₀ r with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hs0 : 0 < s := by linarith
  let f : E → ℝ := B.indicator k
  have hf0 : ∀ z, 0 ≤ f z := fun z ↦ indicator_nonneg (fun z _ ↦ hk0 z) z
  have hfi : Integrable f μ := (integrable_indicator_iff hBm).2
    (hk.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r))
  have hmap : ∀ x, y + s • (x - y) = s • x + (1 - s) • y := fun x ↦ by module
  have hcomp : ∫ x, f (s • x + (1 - s) • y) ∂μ = (s ^ Module.finrank ℝ E)⁻¹ * ∫ z, f z ∂μ := by
    have h := Measure.integral_comp_smul μ (fun z ↦ f (z + (1 - s) • y)) s
    rw [h, integral_add_right_eq_self f, abs_of_pos (by positivity), smul_eq_mul]
  have hfi' : Integrable (fun x ↦ f (s • x + (1 - s) • y)) μ :=
    ((hfi.comp_add_right ((1 - s) • y)).comp_smul hs0.ne')
  have h1 : ∫ x in B, k (y + s • (x - y)) ∂μ ≤ ∫ x, f (s • x + (1 - s) • y) ∂μ := by
    rw [← integral_indicator hBm]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦
      indicator_nonneg (fun z _ ↦ hk0 _) x) hfi' (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ B
    · have h2 : s • x + (1 - s) • y ∈ B :=
        (convex_closedBall x₀ r) hx hy hs0.le (by linarith) (by ring)
      simp only [f]
      rw [indicator_of_mem hx, indicator_of_mem h2, hmap]
    · rw [indicator_of_notMem hx]; exact hf0 _
  refine h1.trans ?_
  rw [hcomp, integral_indicator hBm]
  refine mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg hBm fun z _ ↦ hk0 z)
  rw [← inv_pow]
  gcongr
  rw [inv_le_comm₀ hs0 two_pos]
  linarith

/-- **A Poincaré inequality on a ball `B` of radius `r`**: if `(Dφ(z) w)² ≤ ‖w‖² k(z)` for all
`z, w`, then `∫_B ∫_B (φ x - φ y)² ≤ 2 ^ D (2 r)² μ(B) ∫_B k`. -/
theorem integral_sq_sub_le {φ k : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hk : Continuous k)
    (hk0 : ∀ z, 0 ≤ k z) (hb : ∀ z w, fderiv ℝ φ z w ^ 2 ≤ ‖w‖ ^ 2 * k z) (x₀ : E)
    (r : ℝ) :
    ∫ x in Metric.closedBall x₀ r, ∫ y in Metric.closedBall x₀ r, (φ x - φ y) ^ 2 ∂μ ∂μ ≤
      2 ^ Module.finrank ℝ E * (2 * r) ^ 2 * μ.real (Metric.closedBall x₀ r) *
        ∫ z in Metric.closedBall x₀ r, k z ∂μ := by
  set B := Metric.closedBall x₀ r with hB
  have hBc : IsCompact B := isCompact_closedBall x₀ r
  have hBm : MeasurableSet B := measurableSet_closedBall
  set m := μ.restrict B with hm
  have hfin : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hBc.measure_lt_top.ne
  set J := ∫ z in B, k z ∂μ with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg hBm fun z _ ↦ hk0 z
  set D := Module.finrank ℝ E
  -- integrability of continuous functions on compact products
  have hint2 : ∀ {f : E × E → ℝ}, Continuous f → Integrable f (m.prod m) := fun {f} hf ↦ by
    rw [hm, Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (hBc.prod hBc)
  -- the mean of `k` along the segments, at fixed `s`
  let I : ℝ → ℝ := fun s ↦ ∫ p : E × E, k (p.2 + s • (p.1 - p.2)) ∂(m.prod m)
  have hIc : ∀ s, Continuous fun p : E × E ↦ k (p.2 + s • (p.1 - p.2)) := fun s ↦
    hk.comp ((by fun_prop : Continuous fun q : ℝ × (E × E) ↦ q.2.2 + q.1 • (q.2.1 - q.2.2)).comp
      (continuous_const.prodMk continuous_id : Continuous fun p : E × E ↦ (s, p)))
  have hI1 : ∀ s, 1 / 2 ≤ s → s ≤ 1 → I s ≤ 2 ^ D * μ.real B * J := by
    intro s hs hs1
    simp only [I]
    rw [integral_prod_symm _ (hint2 (hIc s))]
    calc ∫ y, ∫ x, k (y + s • (x - y)) ∂m ∂m ≤ ∫ _y, 2 ^ D * J ∂m := by
          refine setIntegral_mono_on (hint2 (hIc s)).integral_prod_right
            (integrableOn_const hBc.measure_lt_top.ne) hBm fun y hy ↦ ?_
          exact setIntegral_contract_le μ hk hk0 x₀ r hy hs hs1
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring
  have hI2 : ∀ s, I s = I (1 - s) := fun s ↦ by
    simp only [I]
    rw [← integral_prod_swap]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    congr 1
    module
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, I s ≤ 2 ^ D * μ.real B * J := fun s hs ↦ by
    rcases le_total (1 / 2) s with h | h
    · exact hI1 s h hs.2
    · rw [hI2]; exact hI1 _ (by linarith) (by linarith [hs.1])
  -- Fubini
  have hprod : Integrable (Function.uncurry fun (s : ℝ) (p : E × E) ↦ k (p.2 + s • (p.1 - p.2)))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (m.prod m)) := by
    rw [hm, Measure.prod_restrict, Measure.prod_restrict]
    exact (hk.comp (by fun_prop : Continuous fun q : ℝ × (E × E) ↦
      q.2.2 + q.1 • (q.2.1 - q.2.2))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (hBc.prod hBc))
  have hseg : ∀ x y, ∫ s in (0 : ℝ)..1, k (y + s • (x - y)) =
      ∫ s in Icc (0 : ℝ) 1, k (y + s • (x - y)) := fun x y ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have hφc := hφ.continuous
  have hsqc : Continuous fun p : E × E ↦ (φ p.1 - φ p.2) ^ 2 := by fun_prop
  calc ∫ x in B, ∫ y in B, (φ x - φ y) ^ 2 ∂μ ∂μ
      = ∫ p : E × E, (φ p.1 - φ p.2) ^ 2 ∂(m.prod m) := (integral_prod _ (hint2 hsqc)).symm
    _ ≤ ∫ p : E × E, (2 * r) ^ 2 * (∫ s in Icc (0 : ℝ) 1, k (p.2 + s • (p.1 - p.2)))
          ∂(m.prod m) := by
        rw [hm, Measure.prod_restrict]
        have h2 : Integrable (fun p : E × E ↦ ∫ s in Icc (0 : ℝ) 1, k (p.2 + s • (p.1 - p.2)))
            ((μ.prod μ).restrict (B ×ˢ B)) := by
          rw [← Measure.prod_restrict]; exact hprod.integral_prod_right
        refine setIntegral_mono_on (hsqc.continuousOn.integrableOn_compact (hBc.prod hBc))
          (h2.const_mul _) (hBm.prod hBm) fun p hp ↦ ?_
        rw [← hseg]
        refine (sq_sub_le_integral hφ hk hb p.1 p.2).trans ?_
        refine mul_le_mul_of_nonneg_right ?_
          (intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ hk0 _)
        have h3 : ‖p.1 - p.2‖ ≤ 2 * r := by
          rw [← dist_eq_norm]
          have h4 := Metric.mem_closedBall.1 hp.1
          have h5 := Metric.mem_closedBall'.1 hp.2
          linarith [dist_triangle p.1 x₀ p.2]
        gcongr
    _ = (2 * r) ^ 2 * ∫ s in Icc (0 : ℝ) 1, I s := by
        rw [integral_const_mul, ← integral_integral_swap hprod]
    _ ≤ (2 * r) ^ 2 * ∫ _s in Icc (0 : ℝ) 1, 2 ^ D * μ.real B * J := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact setIntegral_mono_on hprod.integral_prod_left
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hI
    _ = _ := by
        rw [setIntegral_const]; simp; ring

end Laplace

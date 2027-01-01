/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GaugeInvariantEnergy
import LGTLean.Models.Orbifold.GroundProfile
import LGTLean.Models.Orbifold.LocalMeasure
import LGTLean.Net.BallPoincare

/-!
# From functions of the complex links to functions on the group

A function `ψ` of the complex links gives a function on `SU(N)^L`, its mean over a small ball around
`u` with the weight of the approximate ground state `exp (-t Φ)` of the scalars
(`LGT.Orbifold.localize`). The map is linear.

* The Kogut–Susskind form of the image is at most the energy of `ψ` along the group
  (`LGT.Orbifold.ksForm_localize_le`).
* The image loses norm only as far as `ψ exp (t Φ)` varies on small balls, which the Poincaré
  inequality bounds by `∫ |∇ψ + t ψ ∇Φ|²` (`LGT.Orbifold.setIntegral_tube_le`).
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure]

/-! ### Weighted integrals over the ball -/

theorem ballWeight_eq_zero {r : ℝ} {Y : L → Matrix n n ℂ}
    (hY : Y ∉ Metric.closedBall (oneLinks (n := n)) r) : ballWeight ν r Y = 0 := by
  have h : Y ∉ Metric.closedBall (oneLinks (n := n)) r ∩ tube r := fun h ↦ hY h.1
  rw [ballWeight, indicator_of_notMem h]

theorem integrable_ballWeight_mul {r : ℝ} (hr : 0 < r) {F : (L → Matrix n n ℂ) → ℝ}
    (hF : Continuous F) : Integrable (fun Y ↦ ballWeight ν r Y * F Y) μ := by
  set B := Metric.closedBall (oneLinks (n := n) (L := L)) r
  have h1 : Integrable (B.indicator F) μ := (integrable_indicator_iff measurableSet_closedBall).2
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  refine (h1.bdd_mul (measurable_ballWeight ν r).aestronglyMeasurable (Eventually.of_forall
    fun Y ↦ (Real.norm_eq_abs _).trans_le (abs_ballWeight_le ν hr Y))).congr
      (Eventually.of_forall fun Y ↦ ?_)
  by_cases hY : Y ∈ B
  · simp only [indicator_of_mem hY]
  · simp only [ballWeight_eq_zero ν hY, zero_mul]

/-- The inequality of Cauchy and Schwarz for the weighted integrals. -/
theorem sq_integral_ballWeight_le {r : ℝ} (hr : 0 < r) {f h : (L → Matrix n n ℂ) → ℝ}
    (hf : Continuous f) (hh : Continuous h) :
    (∫ Y, ballWeight ν r Y * (f Y * h Y) ∂μ) ^ 2 ≤
      (∫ Y, ballWeight ν r Y * f Y ^ 2 ∂μ) * ∫ Y, ballWeight ν r Y * h Y ^ 2 ∂μ := by
  set a := ∫ Y, ballWeight ν r Y * f Y ^ 2 ∂μ with ha
  set b := ∫ Y, ballWeight ν r Y * (f Y * h Y) ∂μ with hb
  set c := ∫ Y, ballWeight ν r Y * h Y ^ 2 ∂μ with hc
  have hi1 : Integrable (fun Y ↦ ballWeight ν r Y * f Y ^ 2) μ :=
    integrable_ballWeight_mul ν hr (hf.pow 2)
  have hi2 : Integrable (fun Y ↦ ballWeight ν r Y * (f Y * h Y)) μ :=
    integrable_ballWeight_mul ν hr (hf.mul hh)
  have hi3 : Integrable (fun Y ↦ ballWeight ν r Y * h Y ^ 2) μ :=
    integrable_ballWeight_mul ν hr (hh.pow 2)
  have h1 : ∀ x : ℝ, 0 ≤ a * (x * x) + 2 * b * x + c := by
    intro x
    have h2 : 0 ≤ ∫ Y, ballWeight ν r Y * (x * f Y + h Y) ^ 2 ∂μ :=
      integral_nonneg fun Y ↦ mul_nonneg (ballWeight_nonneg ν r Y) (sq_nonneg _)
    have h3 : ∫ Y, ballWeight ν r Y * (x * f Y + h Y) ^ 2 ∂μ = x * x * a + 2 * x * b + c := by
      have e1 : ∀ Y, ballWeight ν r Y * (x * f Y + h Y) ^ 2 =
          x * x * (ballWeight ν r Y * f Y ^ 2) + 2 * x * (ballWeight ν r Y * (f Y * h Y)) +
            ballWeight ν r Y * h Y ^ 2 := fun Y ↦ by ring
      have hi12 : Integrable (fun Y ↦ x * x * (ballWeight ν r Y * f Y ^ 2) +
          2 * x * (ballWeight ν r Y * (f Y * h Y))) μ := (hi1.const_mul _).add (hi2.const_mul _)
      simp only [e1]
      rw [integral_add hi12 hi3, integral_add (hi1.const_mul _) (hi2.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [h3] at h2
    linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  nlinarith

/-! ### The map -/

/-- The product of families of matrices, link by link. -/
def linkMul (U Y : L → Matrix n n ℂ) : L → Matrix n n ℂ := fun l ↦ U l * Y l

theorem linkMul_coeLinks (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    linkMul (coeLinks u) Y = act u Y := rfl

variable (μ) in
/-- The squared norm of the approximate ground state on the ball. -/
def ballNorm (r t : ℝ) (Φ : (L → Matrix n n ℂ) → ℝ) : ℝ :=
  ∫ Y, ballWeight ν r Y * Real.exp (-(t * Φ Y)) ^ 2 ∂μ

variable (μ) in
/-- **The function on the group** given by a function `ψ` of the complex links: the component of
`ψ` near `U` along the approximate ground state of the scalars. -/
def localize (r t : ℝ) (Φ ψ : (L → Matrix n n ℂ) → ℝ) (U : L → Matrix n n ℂ) : ℝ :=
  (√(ballNorm ν μ r t Φ))⁻¹ *
    ∫ Y, ballWeight ν r Y * (Real.exp (-(t * Φ Y)) * ψ (linkMul U Y)) ∂μ

variable {r t : ℝ} {Φ ψ : (L → Matrix n n ℂ) → ℝ}

theorem continuous_linkMul_right (U : L → Matrix n n ℂ) : Continuous fun Y ↦ linkMul U Y :=
  continuous_pi fun l ↦ continuous_const.mul (continuous_apply l)

theorem continuous_ground (hΦ : Continuous Φ) (t : ℝ) :
    Continuous fun Y ↦ Real.exp (-(t * Φ Y)) := ((continuous_const.mul hΦ).neg).rexp

theorem ballNorm_pos (hr : 0 < r) (hΦ : Continuous Φ) (t : ℝ) : 0 < ballNorm ν μ r t Φ := by
  have hg := continuous_ground hΦ t
  have hi := integrable_ballWeight_mul (μ := μ) ν hr (hg.pow 2)
  have hsub : Metric.ball (oneLinks (n := n) (L := L)) (r / 2) ⊆
      Function.support fun Y ↦ ballWeight ν r Y * Real.exp (-(t * Φ Y)) ^ 2 := by
    intro Y hY
    have h1 : ‖Y - oneLinks‖ < r / 2 := mem_ball_iff_norm.1 hY
    have h2 : Y ∈ tube r := ⟨1, h1.le⟩
    have h3 : Y ∈ Metric.closedBall (oneLinks (n := n)) r ∩ tube r :=
      ⟨mem_closedBall_iff_norm.2 (by linarith), h2⟩
    have h4 : 0 < ballWeight ν r Y := by
      rw [ballWeight, indicator_of_mem h3]
      exact inv_pos.2 ((measure_nearOne_pos (L := L) ν (half_pos hr)).trans_le (le_hits ν h2))
    exact (mul_pos h4 (by positivity)).ne'
  rw [ballNorm, integral_pos_iff_support_of_nonneg
    (fun Y ↦ mul_nonneg (ballWeight_nonneg ν r Y) (sq_nonneg _)) hi]
  exact (Metric.measure_ball_pos μ _ (half_pos hr)).trans_le (measure_mono hsub)

/-- The map is linear. -/
theorem localize_sum (hr : 0 < r) (hΦ : Continuous Φ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {ψ : ι → (L → Matrix n n ℂ) → ℝ} (hψ : ∀ i, Continuous (ψ i)) (U : L → Matrix n n ℂ) :
    localize ν μ r t Φ (fun Y ↦ ∑ i ∈ s, c i * ψ i Y) U =
      ∑ i ∈ s, c i * localize ν μ r t Φ (ψ i) U := by
  have hi : ∀ i, Integrable (fun Y ↦ c i * (ballWeight ν r Y *
      (Real.exp (-(t * Φ Y)) * ψ i (linkMul U Y)))) μ := fun i ↦
    (integrable_ballWeight_mul ν hr ((continuous_ground hΦ t).mul
      ((hψ i).comp (continuous_linkMul_right U)))).const_mul _
  have h1 : ∀ Y, ballWeight ν r Y * (Real.exp (-(t * Φ Y)) * ∑ i ∈ s, c i * ψ i (linkMul U Y)) =
      ∑ i ∈ s, c i * (ballWeight ν r Y * (Real.exp (-(t * Φ Y)) * ψ i (linkMul U Y))) := fun Y ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [localize, h1]
  rw [integral_finsetSum _ fun i _ ↦ hi i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  ring

/-- The image is `C¹`. -/
theorem contDiff_localize (hr : 0 < r) (hΦ : Continuous Φ) (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (localize ν μ r t Φ ψ) := by
  set B := Metric.closedBall (oneLinks (n := n) (L := L)) r with hB
  have hg := continuous_ground hΦ t
  let d : (L → Matrix n n ℂ) → ℝ := fun Y ↦ ballWeight ν r Y * Real.exp (-(t * Φ Y))
  have hdm : Measurable d := (measurable_ballWeight ν r).mul hg.measurable
  have hd0 : ∀ Y, 0 ≤ d Y := fun Y ↦ mul_nonneg (ballWeight_nonneg ν r Y) (Real.exp_pos _).le
  let Q : Measure (L → Matrix n n ℂ) := μ.withDensity fun Y ↦ ENNReal.ofReal (d Y)
  have hf : ContDiff ℝ (1 : ℕ∞) (Function.uncurry fun U Y ↦ ψ (linkMul U Y)) := by
    refine hψ.comp (contDiff_pi.2 fun l ↦ ?_)
    exact (contDiff_pi.1 contDiff_fst l).mul (contDiff_pi.1 contDiff_snd l)
  have hQ : Q B ≠ ⊤ := by
    have h1 : Integrable d μ := integrable_ballWeight_mul ν hr hg
    have h2 : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal h1.2
    exact measure_ne_top _ _
  have h := hf.parametric_integral (μ := Q) (isCompact_closedBall _ _) (Set.Subset.refl B) hQ
  have he : localize ν μ r t Φ ψ = fun U ↦ (√(ballNorm ν μ r t Φ))⁻¹ *
      ∫ Y in B, ψ (linkMul U Y) ∂Q := by
    funext U
    rw [localize]
    congr 1
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hdm.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun Y ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
    simp only
    by_cases hY : Y ∈ B
    · rw [indicator_of_mem hY, ENNReal.toReal_ofReal (hd0 Y), smul_eq_mul]
      simp only [d]; ring
    · rw [indicator_of_notMem hY, ballWeight_eq_zero ν hY, zero_mul]
  rw [he]
  exact contDiff_const.mul h

/-- The derivative of the image along the group. -/
theorem fderiv_localize (hr : 0 < r) (hΦ : Continuous Φ) (hψ : IsTest ψ)
    (u : L → specialUnitaryGroup n ℂ) (T : L → Matrix n n ℂ) :
    fderiv ℝ (localize ν μ r t Φ ψ) (coeLinks u) (fun l ↦ T l * coeLinks u l) =
      (√(ballNorm ν μ r t Φ))⁻¹ * ∫ Y, ballWeight ν r Y * (Real.exp (-(t * Φ Y)) *
        fderiv ℝ ψ (act u Y) (fun l ↦ T l * act u Y l)) ∂μ := by
  have hψc := hψ.contDiff
  have hg := continuous_ground hΦ t
  set B := Metric.closedBall (oneLinks (n := n) (L := L)) r with hB
  let W : L → Matrix n n ℂ := fun l ↦ T l * coeLinks u l
  have hline : ∀ (s : ℝ) Y, linkMul (coeLinks u + s • W) Y = act u Y + s • linkMul W Y := by
    intro s Y
    funext l
    simp only [linkMul, Pi.add_apply, Pi.smul_apply, Matrix.add_mul, Matrix.smul_mul]
    rfl
  have hWY : ∀ Y, linkMul W Y = fun l ↦ T l * act u Y l := fun Y ↦ funext fun l ↦
    Matrix.mul_assoc _ _ _
  -- bounds
  obtain ⟨M, hM⟩ := (hψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hψc.continuous_fderiv one_ne_zero)
  have hWc : Continuous fun Y ↦ linkMul W Y := continuous_linkMul_right W
  let F : ℝ → (L → Matrix n n ℂ) → ℝ := fun s Y ↦
    ballWeight ν r Y * (Real.exp (-(t * Φ Y)) * ψ (linkMul (coeLinks u + s • W) Y))
  let F' : ℝ → (L → Matrix n n ℂ) → ℝ := fun s Y ↦ ballWeight ν r Y *
    (Real.exp (-(t * Φ Y)) * fderiv ℝ ψ (linkMul (coeLinks u + s • W) Y) (linkMul W Y))
  have hbd : Integrable (fun Y ↦ ballWeight ν r Y *
      (Real.exp (-(t * Φ Y)) * (M * ‖linkMul W Y‖))) μ :=
    integrable_ballWeight_mul ν hr (hg.mul (continuous_const.mul hWc.norm))
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (Eventually.of_forall fun s ↦ (integrable_ballWeight_mul ν hr (hg.mul
      (hψc.continuous.comp (continuous_linkMul_right _)))).aestronglyMeasurable)
    (integrable_ballWeight_mul ν hr (hg.mul (hψc.continuous.comp (continuous_linkMul_right _))))
    (integrable_ballWeight_mul ν hr (hg.mul (((hψc.continuous_fderiv one_ne_zero).comp
      (continuous_linkMul_right _)).clm_apply hWc))).aestronglyMeasurable
    (Eventually.of_forall fun Y s _ ↦ by
      simp only [F']
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (ballWeight_nonneg ν r Y),
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have := ballWeight_nonneg ν r Y
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)))
    hbd (Eventually.of_forall fun Y s _ ↦ by
      simp only [F, F']
      refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
      have e1 : HasDerivAt (fun s : ℝ ↦ linkMul (coeLinks u + s • W) Y) (linkMul W Y) s := by
        simp only [hline]
        have h2 := ((hasDerivAt_id s).smul_const (linkMul W Y)).const_add (act u Y)
        rwa [one_smul] at h2
      exact (hψc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s e1)).2
  have h2 := fderiv_eq_of_hasDerivAt (contDiff_localize (μ := μ) (t := t) ν hr hΦ hψc)
    (x := coeLinks u) (y := W) (h1.const_mul (√(ballNorm ν μ r t Φ))⁻¹)
  change fderiv ℝ (localize ν μ r t Φ ψ) (coeLinks u) W = _
  rw [h2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  simp only [F', hline, zero_smul, add_zero, hWY]

/-! ### The energy of the image -/

theorem sq_localize_le (hr : 0 < r) (hΦ : Continuous Φ) (hψ : Continuous ψ)
    (u : L → specialUnitaryGroup n ℂ) : localize ν μ r t Φ ψ (coeLinks u) ^ 2 ≤
      ∫ Y, ballWeight ν r Y * ψ (act u Y) ^ 2 ∂μ := by
  have hZ := ballNorm_pos (μ := μ) ν hr hΦ t
  have h := sq_integral_ballWeight_le (μ := μ) ν hr (continuous_ground hΦ t)
    (hψ.comp (continuous_linkMul_right (coeLinks u)))
  rw [localize, mul_pow, inv_pow, Real.sq_sqrt hZ.le, ← div_eq_inv_mul, div_le_iff₀ hZ, mul_comm]
  exact h

theorem sqF_groupGrad_localize_le [Nonempty n] (hr : 0 < r) (hΦ : Continuous Φ) (hψ : IsTest ψ)
    (u : L → specialUnitaryGroup n ℂ) :
    sqF (groupGrad (localize ν μ r t Φ ψ) (coeLinks u)) ≤
      ∫ Y, ballWeight ν r Y * sqF (groupGrad ψ (act u Y)) ∂μ := by
  have hZ := ballNorm_pos (μ := μ) ν hr hΦ t
  set T := groupGrad (localize ν μ r t Φ ψ) (coeLinks u) with hT
  have hT0 := sqF_nonneg T
  set J := ∫ Y, ballWeight ν r Y * sqF (groupGrad ψ (act u Y)) ∂μ with hJ
  have hcg : Continuous fun Y ↦ sqF (groupGrad ψ (act u Y)) :=
    (continuous_sqF.comp (continuous_groupGrad hψ.contDiff)).comp
      (continuous_linkMul_right (coeLinks u))
  have hJ0 : 0 ≤ J := integral_nonneg fun Y ↦
    mul_nonneg (ballWeight_nonneg ν r Y) (sqF_nonneg _)
  let D : (L → Matrix n n ℂ) → ℝ := fun Y ↦ fderiv ℝ ψ (act u Y) fun l ↦ T l * act u Y l
  have hac : Continuous fun Y ↦ act u Y := continuous_linkMul_right (coeLinks u)
  have hDc : Continuous D := ((hψ.contDiff.continuous_fderiv one_ne_zero).comp hac).clm_apply
    (continuous_pi fun l ↦ continuous_const.mul ((continuous_apply l).comp hac))
  have hlie : ∀ l, (T l)ᴴ = -T l ∧ trace (T l) = 0 := fun l ↦
    ⟨conjTranspose_lieProj _, trace_lieProj _⟩
  have h1 : sqF T = (√(ballNorm ν μ r t Φ))⁻¹ *
      ∫ Y, ballWeight ν r Y * (Real.exp (-(t * Φ Y)) * D Y) ∂μ := by
    rw [← fderiv_localize ν hr hΦ hψ u T, ← innF_grad, hT, innF_grad_groupGrad]
  have h2 := sq_integral_ballWeight_le (μ := μ) ν hr (continuous_ground hΦ t) hDc
  have h3 : ∫ Y, ballWeight ν r Y * D Y ^ 2 ∂μ ≤ sqF T * J := by
    rw [hJ, ← integral_const_mul]
    refine integral_mono (integrable_ballWeight_mul ν hr (hDc.pow 2))
      ((integrable_ballWeight_mul ν hr hcg).const_mul _) fun Y ↦ ?_
    have := mul_le_mul_of_nonneg_left (fderiv_orbit_sq_le ψ (act u Y) T hlie)
      (ballWeight_nonneg ν r Y)
    simp only [D]
    linarith
  have h4 : sqF T * sqF T ≤ sqF T * J := by
    calc sqF T * sqF T = (√(ballNorm ν μ r t Φ))⁻¹ ^ 2 *
          (∫ Y, ballWeight ν r Y * (Real.exp (-(t * Φ Y)) * D Y) ∂μ) ^ 2 := by
          rw [← mul_pow, ← h1, pow_two]
      _ ≤ (ballNorm ν μ r t Φ)⁻¹ * (ballNorm ν μ r t Φ * (sqF T * J)) := by
          rw [inv_pow, Real.sq_sqrt hZ.le]
          have : (∫ Y, ballWeight ν r Y * (Real.exp (-(t * Φ Y)) * D Y) ∂μ) ^ 2 ≤
              ballNorm ν μ r t Φ * (sqF T * J) :=
            h2.trans (mul_le_mul_of_nonneg_left h3 hZ.le)
          gcongr
      _ = _ := by field_simp
  rcases hT0.eq_or_lt with h | h
  · rw [← h]; exact hJ0
  · exact le_of_mul_le_mul_left h4 h

set_option maxHeartbeats 360000 in
-- The comparison uses both the ambient and the group gradients under the integral.
/-- **The energy of the image** on the group is at most the energy along the group. -/
theorem ksForm_localize_le [Nonempty n] (hr : 0 < r) (hΦ : Continuous Φ) (hψ : IsTest ψ)
    {S : (L → Matrix n n ℂ) → ℝ} (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {ω : ℝ}
    (hω : ∀ (u : L → specialUnitaryGroup n ℂ), ∀ Y ∈ Metric.closedBall (oneLinks (n := n)) r,
      |S (act u Y) - S (coeLinks u)| ≤ ω) :
    ksForm ν S (localize ν μ r t Φ ψ) ≤
      ∫ Y in tube r, (1 / 2 * sqF (groupGrad ψ Y) + (S Y + ω) * ψ Y ^ 2) ∂μ := by
  have hψc := hψ.contDiff.continuous
  have hsq := hasCompactSupport_sq hψ.hasCompactSupport
  have hcg : Continuous fun Y ↦ sqF (groupGrad ψ Y) :=
    continuous_sqF.comp (continuous_groupGrad hψ.contDiff)
  let H : (L → Matrix n n ℂ) → ℝ := fun Y ↦
    1 / 2 * sqF (groupGrad ψ Y) + (S Y + ω) * ψ Y ^ 2
  have hHc : Continuous H := (continuous_const.mul hcg).add
    ((hSc.add continuous_const).mul (hψc.pow 2))
  have hgs : HasCompactSupport fun Y ↦ sqF (groupGrad ψ Y) :=
    (hψ.hasCompactSupport.fderiv ℝ).mono fun Y hY h' ↦ hY (by
      change sqF (groupGrad ψ Y) = 0
      have h1 : groupGrad ψ Y = 0 := by
        funext l
        simp [groupGrad, grad_eq_zero h', lieProj]
      rw [h1]; simp [sqF])
  have hHs : HasCompactSupport H := hgs.mul_left.add hsq.mul_left
  have hloc := integral_ballWeight_act (μ := μ) ν hr hHc hHs
  rw [ksForm, ← hloc.2]
  have hac : ∀ u : L → specialUnitaryGroup n ℂ, Continuous fun Y ↦ act u Y := fun u ↦
    continuous_linkMul_right (coeLinks u)
  have hlc : ContDiff ℝ 1 (localize ν μ r t Φ ψ) := contDiff_localize ν hr hΦ hψ.contDiff
  refine integral_mono (integrable_coeLinks ν ((continuous_const.mul (continuous_sqF.comp
    (continuous_groupGrad hlc))).add (hSc.mul (hlc.continuous.pow 2)))) hloc.1 fun u ↦ ?_
  have h1 := sqF_groupGrad_localize_le (μ := μ) (t := t) ν hr hΦ hψ u
  have h2 := mul_le_mul_of_nonneg_left (sq_localize_le (μ := μ) (t := t) ν hr hΦ hψc u)
    (hS (coeLinks u))
  have hi1 : Integrable (fun Y ↦ ballWeight ν r Y * sqF (groupGrad ψ (act u Y))) μ :=
    integrable_ballWeight_mul ν hr (hcg.comp (hac u))
  have hi2 : Integrable (fun Y ↦ ballWeight ν r Y * ψ (act u Y) ^ 2) μ :=
    integrable_ballWeight_mul ν hr ((hψc.comp (hac u)).pow 2)
  have h3 : 1 / 2 * (∫ Y, ballWeight ν r Y * sqF (groupGrad ψ (act u Y)) ∂μ) +
      S (coeLinks u) * (∫ Y, ballWeight ν r Y * ψ (act u Y) ^ 2 ∂μ) ≤
        ∫ Y, ballWeight ν r Y * H (act u Y) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
    refine integral_mono ((hi1.const_mul _).add (hi2.const_mul _))
      (integrable_ballWeight_mul ν hr (hHc.comp (hac u))) fun Y ↦ ?_
    by_cases hY : Y ∈ Metric.closedBall (oneLinks (n := n)) r
    · have h4 := (abs_le.1 (hω u Y hY)).1
      have h5 : S (coeLinks u) * ψ (act u Y) ^ 2 ≤ (S (act u Y) + ω) * ψ (act u Y) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h6 := mul_le_mul_of_nonneg_left h5 (ballWeight_nonneg ν r Y)
      simp only [H]
      linarith
    · simp [ballWeight_eq_zero ν hY]
  simp only
  linarith

/-! ### The norm of the image -/

/-- The loss of norm on one ball: the distance of `h = g φ` from the multiples of `g`, with the
weight of the ball, is bounded by the gradient of `φ`. -/
theorem ball_loss_le (hr : 0 < r) {g h φ k : (L → Matrix n n ℂ) → ℝ} (hg : Continuous g)
    (hg0 : ∀ Y, 0 ≤ g Y) (hg1 : ∀ Y, g Y ≤ 1)
    (hZ : 0 < ∫ Y, ballWeight ν r Y * g Y ^ 2 ∂μ) (hh : Continuous h) (hφ : ContDiff ℝ 1 φ)
    (hgφ : ∀ Y, h Y = g Y * φ Y) (hkc : Continuous k) (hk0 : ∀ z, 0 ≤ k z)
    (hkb : ∀ z w, fderiv ℝ φ z w ^ 2 ≤ ‖w‖ ^ 2 * k z) :
    ∫ Y, ballWeight ν r Y * h Y ^ 2 ∂μ -
        (∫ Y, ballWeight ν r Y * (g Y * h Y) ∂μ) ^ 2 / ∫ Y, ballWeight ν r Y * g Y ^ 2 ∂μ ≤
      ((haarLinks ν L).real (nearOne (n := n) (r / 2)))⁻¹ *
        (2 ^ Module.finrank ℝ (L → Matrix n n ℂ) * (2 * r) ^ 2 *
          ∫ z in Metric.closedBall (oneLinks (n := n)) r, k z ∂μ) := by
  set D := Module.finrank ℝ (L → Matrix n n ℂ) with hD
  set B := Metric.closedBall (oneLinks (n := n) (L := L)) r with hB
  set p := (haarLinks ν L).real (nearOne (n := n) (r / 2)) with hp
  have hp0 : 0 < p := measure_nearOne_pos ν (half_pos hr)
  have hμB : 0 < μ.real B := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos μ _ hr).ne' measure_closedBall_lt_top.ne
  set Z := ∫ Y, ballWeight ν r Y * g Y ^ 2 ∂μ with hZdef
  set I := ∫ Y, ballWeight ν r Y * h Y ^ 2 ∂μ with hI
  set b := ∫ Y, ballWeight ν r Y * (g Y * h Y) ∂μ with hb
  have hi1 : Integrable (fun Y ↦ ballWeight ν r Y * h Y ^ 2) μ :=
    integrable_ballWeight_mul ν hr (hh.pow 2)
  have hi2 : Integrable (fun Y ↦ ballWeight ν r Y * (g Y * h Y)) μ :=
    integrable_ballWeight_mul ν hr (hg.mul hh)
  have hi3 : Integrable (fun Y ↦ ballWeight ν r Y * g Y ^ 2) μ :=
    integrable_ballWeight_mul ν hr (hg.pow 2)
  -- subtraction of a multiple of `g`
  have hsub : ∀ y ∈ B, I - b ^ 2 / Z ≤ p⁻¹ * ∫ x in B, (φ x - φ y) ^ 2 ∂μ := by
    intro y _
    set c := φ y
    have h1 : ∫ Y, ballWeight ν r Y * (h Y - c * g Y) ^ 2 ∂μ = I - 2 * c * b + c ^ 2 * Z := by
      have e1 : ∀ Y, ballWeight ν r Y * (h Y - c * g Y) ^ 2 =
          (ballWeight ν r Y * h Y ^ 2 - 2 * c * (ballWeight ν r Y * (g Y * h Y))) +
            c ^ 2 * (ballWeight ν r Y * g Y ^ 2) := fun Y ↦ by ring
      have hi12 : Integrable (fun Y ↦ ballWeight ν r Y * h Y ^ 2 -
          2 * c * (ballWeight ν r Y * (g Y * h Y))) μ := hi1.sub (hi2.const_mul _)
      simp only [e1]
      rw [integral_add hi12 (hi3.const_mul _), integral_sub hi1 (hi2.const_mul _),
        integral_const_mul, integral_const_mul]
    have h2 : I - b ^ 2 / Z ≤ I - 2 * c * b + c ^ 2 * Z := by
      have h3 : 0 ≤ (b - c * Z) ^ 2 / Z := by positivity
      have h4 : (b - c * Z) ^ 2 / Z = b ^ 2 / Z - 2 * c * b + c ^ 2 * Z := by
        field_simp; ring
      linarith
    refine h2.trans ?_
    rw [← h1, ← integral_const_mul, ← integral_indicator measurableSet_closedBall]
    refine integral_mono_of_nonneg (Eventually.of_forall fun Y ↦
      mul_nonneg (ballWeight_nonneg ν r Y) (sq_nonneg _))
      ((integrable_indicator_iff measurableSet_closedBall).2
        (((continuous_const.mul ((hφ.continuous.sub
          continuous_const).pow 2))).continuousOn.integrableOn_compact
            (isCompact_closedBall _ _))) (Eventually.of_forall fun Y ↦ ?_)
    simp only
    by_cases hY : Y ∈ B
    · rw [indicator_of_mem hY]
      have e1 : h Y - c * g Y = g Y * (φ Y - c) := by rw [hgφ]; ring
      have e2 : g Y ^ 2 ≤ 1 := pow_le_one₀ (hg0 Y) (hg1 Y)
      have e3 : ballWeight ν r Y ≤ p⁻¹ := (le_abs_self _).trans (abs_ballWeight_le ν hr Y)
      rw [e1, mul_pow]
      exact mul_le_mul e3 (mul_le_of_le_one_left (sq_nonneg _) e2) (by positivity)
        (inv_pos.2 hp0).le
    · rw [indicator_of_notMem hY, ballWeight_eq_zero ν hY, zero_mul]
  -- the Poincaré inequality
  have hP := Laplace.integral_sq_sub_le μ hφ hkc hk0 hkb (oneLinks (n := n) (L := L)) r
  have hint : Integrable (fun y ↦ ∫ x in B, (φ x - φ y) ^ 2 ∂μ) (μ.restrict B) := by
    have h1 : Integrable (fun q : (L → Matrix n n ℂ) × (L → Matrix n n ℂ) ↦
        (φ q.1 - φ q.2) ^ 2) ((μ.restrict B).prod (μ.restrict B)) := by
      rw [Measure.prod_restrict]
      exact (((hφ.continuous.comp continuous_fst).sub
        (hφ.continuous.comp continuous_snd)).pow 2).continuousOn.integrableOn_compact
          ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    exact h1.integral_prod_right
  have hswap : ∫ y in B, ∫ x in B, (φ x - φ y) ^ 2 ∂μ ∂μ =
      ∫ x in B, ∫ y in B, (φ x - φ y) ^ 2 ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only
    ring
  have h5 : μ.real B * (I - b ^ 2 / Z) ≤
      p⁻¹ * ∫ y in B, ∫ x in B, (φ x - φ y) ^ 2 ∂μ ∂μ := by
    rw [← smul_eq_mul (μ.real B), ← setIntegral_const, ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
      (hint.const_mul _) measurableSet_closedBall hsub
  refine le_of_mul_le_mul_left (h5.trans ?_) hμB
  rw [hswap]
  calc _ ≤ p⁻¹ * (2 ^ D * (2 * r) ^ 2 * μ.real B * ∫ z in B, k z ∂μ) :=
        mul_le_mul_of_nonneg_left hP (inv_pos.2 hp0).le
    _ = _ := by ring

/-- The gradient of `ψ exp (t Φ)`. -/
theorem sqF_grad_mul_exp_pos (hψ : ContDiff ℝ 1 ψ) (hΦ : ContDiff ℝ 1 Φ) (t : ℝ)
    (Y : L → Matrix n n ℂ) : sqF (grad (fun Y ↦ ψ Y * Real.exp (t * Φ Y)) Y) =
      Real.exp (t * Φ Y) ^ 2 * sqF (grad ψ Y + (t * ψ Y) • grad Φ Y) := by
  have he : ContDiff ℝ 1 fun Y ↦ Real.exp (t * Φ Y) := (contDiff_const.mul hΦ).exp
  have h1 : grad (fun Y ↦ Real.exp (t * Φ Y)) Y = (t * Real.exp (t * Φ Y)) • grad Φ Y :=
    grad_comp (T := fun x ↦ Real.exp (t * x)) (T' := fun x ↦ t * Real.exp (t * x))
      (fun x ↦ by
        have h : HasDerivAt (fun x : ℝ ↦ t * x) (t * 1) x := (hasDerivAt_id x).const_mul t
        exact h.exp.congr_deriv (by ring)) hΦ Y
  rw [← sqF_smul, grad_mul hψ he, h1]
  congr 1
  module

/-- The derivative of a function in moved coordinates. -/
theorem fderiv_comp_act_sq_le {φ : (L → Matrix n n ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (u : L → specialUnitaryGroup n ℂ) (z w : L → Matrix n n ℂ) :
    fderiv ℝ (fun Y ↦ φ (act u Y)) z w ^ 2 ≤
      ‖w‖ ^ 2 * (Fintype.card L * sqF (grad φ (act u z))) := by
  have e1 : fderiv ℝ (fun Y ↦ φ (act u Y)) z w = fderiv ℝ φ (act u z) (act u w) := by
    have h1 : HasFDerivAt (fun Y ↦ φ (act u Y)) ((fderiv ℝ φ (act u z)).comp
        ((linkAction L (isUnitaryHom_subtype (n := n)) u).toContinuousLinearEquiv :
          (L → Matrix n n ℂ) →L[ℝ] (L → Matrix n n ℂ))) z :=
      (hφ.differentiable one_ne_zero (act u z)).hasFDerivAt.comp z
        (linkAction L (isUnitaryHom_subtype (n := n)) u).toContinuousLinearEquiv.hasFDerivAt
    rw [h1.fderiv]; rfl
  rw [e1, ← innF_grad]
  refine (innF_sq_le _ _).trans ?_
  rw [sqF_act]
  have e2 : sqF w ≤ Fintype.card L * ‖w‖ ^ 2 := by
    rw [sqF, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun l _ ↦ by gcongr; exact norm_le_pi_norm w l
  calc _ ≤ sqF (grad φ (act u z)) * (Fintype.card L * ‖w‖ ^ 2) := by
        have := sqF_nonneg (grad φ (act u z)); gcongr
    _ = _ := by ring

/-- The loss of norm of the image on the ball around one group element. -/
theorem localize_loss_le (hr : 0 < r) (hΦ : ContDiff ℝ 1 Φ) (ht : 0 ≤ t)
    (hΦ0 : ∀ Y, 0 ≤ Φ Y) (hinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, Φ (act u Y) = Φ Y)
    {m : ℝ} (hm : ∀ Y ∈ Metric.closedBall (oneLinks (n := n)) r, t * Φ Y ≤ m) (hψ : IsTest ψ)
    (u : L → specialUnitaryGroup n ℂ) :
    ∫ Y, ballWeight ν r Y * ψ (act u Y) ^ 2 ∂μ ≤ localize ν μ r t Φ ψ (coeLinks u) ^ 2 +
      2 ^ Module.finrank ℝ (L → Matrix n n ℂ) * (2 * r) ^ 2 *
        (Fintype.card L * Real.exp (2 * m)) *
          ((haarLinks ν L).real (nearOne (n := n) (r / 2)))⁻¹ *
        ∫ Y in Metric.closedBall (oneLinks (n := n)) r,
          sqF (grad ψ (act u Y) + (t * ψ (act u Y)) • grad Φ (act u Y)) ∂μ := by
  set D := Module.finrank ℝ (L → Matrix n n ℂ) with hD
  set B := Metric.closedBall (oneLinks (n := n) (L := L)) r with hB
  have hψc := hψ.contDiff.continuous
  have hΦc := hΦ.continuous
  have hac : ∀ u : L → specialUnitaryGroup n ℂ, Continuous fun Y ↦ act u Y := fun u ↦
    continuous_linkMul_right (coeLinks u)
  -- the quotient by the approximate ground state
  let φ : (L → Matrix n n ℂ) → ℝ := fun Y ↦ ψ Y * Real.exp (t * Φ Y)
  have he : ContDiff ℝ 1 fun Y ↦ Real.exp (t * Φ Y) := (contDiff_const.mul hΦ).exp
  have hφ : ContDiff ℝ 1 φ := hψ.contDiff.mul he
  let A : (L → Matrix n n ℂ) → ℝ := fun Y ↦ sqF (grad ψ Y + (t * ψ Y) • grad Φ Y)
  have hAc : Continuous A := continuous_sqF.comp ((continuous_grad hψ.contDiff).add
    ((continuous_const.mul hψc).smul (continuous_grad hΦ)))
  have hA0 : ∀ Y, 0 ≤ A Y := fun Y ↦ sqF_nonneg _
  have hgφ : ∀ Y, sqF (grad φ Y) = Real.exp (t * Φ Y) ^ 2 * A Y := fun Y ↦
    sqF_grad_mul_exp_pos hψ.contDiff hΦ t Y
  set p := (haarLinks ν L).real (nearOne (n := n) (r / 2)) with hp
  have hp0 : 0 < p := measure_nearOne_pos ν (half_pos hr)
  set K := 2 ^ D * (2 * r) ^ 2 * (Fintype.card L * Real.exp (2 * m)) * p⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  have hZ := ballNorm_pos (μ := μ) ν hr hΦc t
  have hactd : ContDiff ℝ 1 fun Y : L → Matrix n n ℂ ↦ act u Y :=
    (linkAction L (isUnitaryHom_subtype (n := n)) u).toContinuousLinearEquiv.contDiff
  let k : (L → Matrix n n ℂ) → ℝ := fun z ↦ Fintype.card L * sqF (grad φ (act u z))
  have hkc : Continuous k := continuous_const.mul ((continuous_sqF_grad hφ).comp (hac u))
  have hloc : localize ν μ r t Φ ψ (coeLinks u) ^ 2 =
      (∫ Y, ballWeight ν r Y * (Real.exp (-(t * Φ Y)) * ψ (act u Y)) ∂μ) ^ 2 /
        ballNorm ν μ r t Φ := by
    rw [localize, mul_pow, inv_pow, Real.sq_sqrt hZ.le, ← div_eq_inv_mul]; rfl
  have h1 := ball_loss_le (μ := μ) ν hr (g := fun Y ↦ Real.exp (-(t * Φ Y)))
    (h := fun Y ↦ ψ (act u Y)) (φ := fun Y ↦ φ (act u Y)) (k := k) (continuous_ground hΦc t)
    (fun Y ↦ (Real.exp_pos _).le)
    (fun Y ↦ Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (hΦ0 Y)))) hZ
    (hψc.comp (hac u)) (hφ.comp hactd) (fun Y ↦ by
      simp only [φ, hinv]
      have : Real.exp (-(t * Φ Y)) * Real.exp (t * Φ Y) = 1 := by rw [← Real.exp_add]; simp
      linear_combination -(ψ (act u Y)) * this) hkc
    (fun z ↦ mul_nonneg (Nat.cast_nonneg _) (sqF_nonneg _)) (fderiv_comp_act_sq_le hφ u)
  have hk1 : ∫ z in B, k z ∂μ ≤ Fintype.card L * Real.exp (2 * m) * ∫ Y in B, A (act u Y) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hkc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      ((continuous_const.mul (hAc.comp (hac u))).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)) measurableSet_closedBall fun Y hY ↦ ?_
    simp only [k]
    rw [hgφ, hinv, ← Real.exp_natCast_mul]
    have e1 : Real.exp ((2 : ℕ) * (t * Φ Y)) ≤ Real.exp (2 * m) :=
      Real.exp_le_exp.2 (by push_cast; linarith [hm Y hY])
    have := hA0 (act u Y)
    rw [mul_assoc]
    gcongr
  have h2 : p⁻¹ * (2 ^ D * (2 * r) ^ 2 * ∫ z in B, k z ∂μ) ≤ K * ∫ Y in B, A (act u Y) ∂μ := by
    calc _ ≤ p⁻¹ * (2 ^ D * (2 * r) ^ 2 *
          (Fintype.card L * Real.exp (2 * m) * ∫ Y in B, A (act u Y) ∂μ)) := by gcongr
      _ = _ := by rw [hK]; ring
  have h3 := h1.trans h2
  rw [hloc]
  change _ - _ / ballNorm ν μ r t Φ ≤ _ at h3
  linarith

/-- **The loss of norm** is bounded by the gradient relative to the approximate ground state. The
constant depends only on the dimension. -/
theorem setIntegral_tube_le (hr : 0 < r) (hΦ : ContDiff ℝ 1 Φ) (ht : 0 ≤ t)
    (hΦ0 : ∀ Y, 0 ≤ Φ Y) (hinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, Φ (act u Y) = Φ Y)
    {m : ℝ} (hm : ∀ Y ∈ Metric.closedBall (oneLinks (n := n)) r, t * Φ Y ≤ m) (hψ : IsTest ψ) :
    ∫ Y in tube r, ψ Y ^ 2 ∂μ ≤ ksNorm ν (localize ν μ r t Φ ψ) +
      50 ^ Module.finrank ℝ (L → Matrix n n ℂ) * Fintype.card L * (2 * r) ^ 2 * Real.exp (2 * m) *
        ∫ Y, sqF (grad ψ Y + (t * ψ Y) • grad Φ Y) ∂μ := by
  set D := Module.finrank ℝ (L → Matrix n n ℂ) with hD
  set B := Metric.closedBall (oneLinks (n := n) (L := L)) r with hB
  have hψc := hψ.contDiff.continuous
  have hsq := hasCompactSupport_sq hψ.hasCompactSupport
  have hΦc := hΦ.continuous
  have hac : ∀ u : L → specialUnitaryGroup n ℂ, Continuous fun Y ↦ act u Y := fun u ↦
    continuous_linkMul_right (coeLinks u)
  let A : (L → Matrix n n ℂ) → ℝ := fun Y ↦ sqF (grad ψ Y + (t * ψ Y) • grad Φ Y)
  have hAc : Continuous A := continuous_sqF.comp ((continuous_grad hψ.contDiff).add
    ((continuous_const.mul hψc).smul (continuous_grad hΦ)))
  have hA0 : ∀ Y, 0 ≤ A Y := fun Y ↦ sqF_nonneg _
  have hAs : HasCompactSupport A := by
    refine HasCompactSupport.intro (K := tsupport ψ) hψ.hasCompactSupport fun Y hY ↦ ?_
    have h1 : ψ Y = 0 := image_eq_zero_of_notMem_tsupport hY
    have h2 : fderiv ℝ ψ Y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hY (tsupport_fderiv_subset ℝ h)
    simp [A, h1, grad_eq_zero h2, sqF]
  set p := (haarLinks ν L).real (nearOne (n := n) (r / 2)) with hp
  have hp0 : 0 < p := measure_nearOne_pos ν (half_pos hr)
  set K := 2 ^ D * (2 * r) ^ 2 * (Fintype.card L * Real.exp (2 * m)) * p⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  -- the average over the group
  have h1 := integral_ballWeight_act (μ := μ) ν hr (H := fun Y ↦ ψ Y ^ 2) (hψc.pow 2) hsq
  let J : (L → specialUnitaryGroup n ℂ) → ℝ := fun u ↦ ∫ Y in B, A (act u Y) ∂μ
  have h2 : Integrable J (haarLinks ν L) ∧
      ∫ u, J u ∂(haarLinks ν L) ≤ 5 ^ D * (5 ^ D * p) * ∫ Y, A Y ∂μ :=
    integral_ball_act_le (μ := μ) ν hr hAc hAs hA0
  have hlc : ContDiff ℝ 1 (localize ν μ r t Φ ψ) := contDiff_localize ν hr hΦc hψ.contDiff
  have hi : Integrable (fun u : L → specialUnitaryGroup n ℂ ↦
      localize ν μ r t Φ ψ (coeLinks u) ^ 2) (haarLinks ν L) :=
    integrable_coeLinks ν (hlc.continuous.pow 2)
  have h3 : ∫ Y in tube r, ψ Y ^ 2 ∂μ ≤
      ∫ u, (localize ν μ r t Φ ψ (coeLinks u) ^ 2 + K * J u) ∂(haarLinks ν L) := by
    rw [← h1.2]
    exact integral_mono h1.1 (hi.add (h2.1.const_mul K))
      fun u ↦ localize_loss_le ν hr hΦ ht hΦ0 hinv hm hψ u
  rw [integral_add hi (h2.1.const_mul K), integral_const_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h2.2 hK0
  have h5 : K * (5 ^ D * (5 ^ D * p) * ∫ Y, A Y ∂μ) = (50 : ℝ) ^ D * Fintype.card L *
      (2 * r) ^ 2 * Real.exp (2 * m) * ∫ Y, A Y ∂μ := by
    have e1 : (50 : ℝ) ^ D = 2 ^ D * (5 ^ D * 5 ^ D) := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have e2 : p⁻¹ * p = 1 := inv_mul_cancel₀ hp0.ne'
    rw [hK, e1]
    linear_combination (2 ^ D * (2 * r) ^ 2 * (Fintype.card L * Real.exp (2 * m)) *
      (5 ^ D * 5 ^ D) * ∫ Y, A Y ∂μ) * e2
  rw [h5] at h4
  have h6 : ksNorm ν (localize ν μ r t Φ ψ) =
      ∫ u, localize ν μ r t Φ ψ (coeLinks u) ^ 2 ∂(haarLinks ν L) := rfl
  rw [h6]
  exact h3.trans (add_le_add le_rfl h4)

end LGT.Orbifold

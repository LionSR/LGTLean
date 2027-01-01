/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticDisc
import LGTLean.Net.FourierMoment

/-!
# An exact exponential moment for a particle started at one site

Analytically continue the translation identity for one Fourier coefficient
at a time and use Parseval. This needs only a bounded continuation of the
increments of the energy along one axis near the real locus.

Compare Cedzich, Joye, Werner and Werner, arXiv:2408.02108v1, `extail1.tex`,
equations labelled `Wilambdap` and `itwine`. Here the dispersion is scalar,
time continuous and the initial amplitude constant in momentum.
-/

open Filter ManyBody MeasureTheory Metric Set Topology UnitAddTorus

noncomputable section

namespace ManyBody

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ] {R B : ℝ}

private theorem measurable_param_deriv {f : T → ℂ → ℂ} {z : ℂ}
    (hd : ∀ t, DifferentiableAt ℂ (f t) z)
    (hm : ∀ᶠ w in 𝓝 z, Measurable (fun t ↦ f t w)) :
    Measurable (fun t ↦ deriv (f t) z) := by
  classical
  let F := fun w : ℂ ↦ if Measurable (fun t ↦ f t w) then (fun t ↦ f t w) else 0
  have hF (w) : Measurable (F w) := by
    unfold F
    split <;> first | assumption | exact measurable_zero
  have ht : Tendsto (fun x : ℂ ↦ z + x) (𝓝[≠] 0) (𝓝 z) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ) (a := 0))).const_add z
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℂ))
    (f := fun x t ↦ x⁻¹ * (F (z + x) t - f t z)) (fun x ↦
      measurable_const.mul ((hF (z + x)).sub hm.self_of_nhds)) (tendsto_pi_nhds.mpr fun t ↦ ?_)
  refine (hasDerivAt_iff_tendsto_slope_zero.1 (hd t).hasDerivAt).congr' ?_
  filter_upwards [ht.eventually hm] with x hx
  simp only [F, ite_eq_left hx, smul_eq_mul]

/-- A uniformly bounded family of measurable holomorphic integrands has
holomorphic integral on the half-disc. -/
theorem analyticOnNhd_integral_of_bound {f : T → ℂ → ℂ} (hR : 0 < R)
    (hd : ∀ t, DifferentiableOn ℂ (f t) (ball 0 R))
    (hm : ∀ z ∈ ball (0 : ℂ) R, Measurable (fun t ↦ f t z))
    (hb : ∀ t, ∀ z ∈ ball (0 : ℂ) R, ‖f t z‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t, f t z ∂μ) (ball 0 (R / 2)) := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
  intro z hz
  have hsub : ball (0 : ℂ) (R / 2) ⊆ ball 0 R := ball_subset_ball (half_le_self hR.le)
  have h₁ (t) (w) (hw : w ∈ ball (0 : ℂ) (R / 2)) :=
    (hd t).differentiableAt (isOpen_ball.mem_nhds (hsub hw))
  have h₂ (t) (w) (hw : w ∈ ball (0 : ℂ) (R / 2)) : ‖deriv (f t) w‖ ≤ 2 * B / (R / 2) := by
    have hs : ball w (R / 2) ⊆ ball (0 : ℂ) R := by
      intro v hv
      rw [mem_ball] at hw hv ⊢
      linarith [dist_triangle v w 0]
    refine Complex.norm_deriv_le_div_of_mapsTo_ball ((hd t).mono hs) ?_ (half_pos hR)
    intro v hv
    rw [mem_closedBall, dist_eq_norm_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb t _ (hs hv)) (hb t _ (hsub hw)))
  have h₃ : ∀ᶠ w in 𝓝 z, Measurable (fun t ↦ f t w) :=
    (isOpen_ball.eventually_mem (hsub hz)).mono hm
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t ↦ f t w) (F' := fun w t ↦ deriv (f t) w) (μ := μ)
    (bound := fun _ ↦ 2 * B / (R / 2)) (isOpen_ball.mem_nhds hz)
    (h₃.mono fun _ hw ↦ hw.aestronglyMeasurable)
    (Integrable.of_bound (hm _ (hsub hz)).aestronglyMeasurable B
      (Eventually.of_forall fun t ↦ hb t _ (hsub hz)))
    (measurable_param_deriv (fun t ↦ h₁ t z hz) h₃).aestronglyMeasurable
    (Eventually.of_forall h₂) (integrable_const _)
    (Eventually.of_forall fun t w hw ↦ (h₁ t w hw).hasDerivAt)
  exact h.2.differentiableAt.differentiableWithinAt

end ManyBody

namespace LGT

variable {D : ℕ} {E : UnitAddTorus (Fin D) → ℝ} {j : Fin D} {R B : ℝ}

/-- A holomorphic continuation of angular translations with a uniform
bound on the change of energy, independent of its additive constant. -/
structure IsAnalyticShift (E : UnitAddTorus (Fin D) → ℝ) (j : Fin D)
    (R B : ℝ) (A : UnitAddTorus (Fin D) → ℂ → ℂ) : Prop where
  pos : 0 < R
  real : ∀ t (x : ℝ), A t x = E (t + momentumShift j x)
  measurable : ∀ z ∈ ball (0 : ℂ) R, Measurable (fun t ↦ A t z)
  diff : ∀ t, DifferentiableOn ℂ (A t) (ball 0 R)
  bound : ∀ t, ∀ z ∈ ball (0 : ℂ) R, ‖A t z - A t 0‖ ≤ B

namespace IsAnalyticShift

variable {A : UnitAddTorus (Fin D) → ℂ → ℂ} (h : IsAnalyticShift E j R B A)

include h

theorem norm_phase {u : ℝ} (hu : 0 ≤ u) (t) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    ‖Complex.exp (-Complex.I * u * A t w)‖ ≤ Real.exp (u * B) := by
  have h₀ : (A t 0).im = 0 := by
    simpa only [Complex.ofReal_zero, Complex.ofReal_im] using congrArg Complex.im (h.real t 0)
  have hi := (Complex.im_le_norm _).trans (h.bound t w hw)
  rw [Complex.sub_im, h₀, sub_zero] at hi
  simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero,
    Complex.ofReal_im, Complex.neg_im, Complex.I_im, Complex.ofReal_re, Complex.mul_im]
  exact Real.exp_le_exp.mpr (by convert mul_le_mul_of_nonneg_left hi hu using 1; ring)

/-- Translation of the Fourier argument through an imaginary angle
multiplies each site amplitude by a real exponential. -/
theorem siteAmplitude_imaginary {u : ℝ} (hu : 0 ≤ u) (z : Fin D → ℤ)
    {s : ℝ} (hs : |s| < R / 2) :
    siteAmplitude (fun t ↦ Complex.exp (-Complex.I * u * A t (s * Complex.I))) z =
      (Real.exp (s * z j) : ℂ) *
        siteAmplitude (fun t ↦ Complex.exp (-Complex.I * u * E t)) z := by
  let f := fun w : ℂ ↦ siteAmplitude (fun t ↦ Complex.exp (-Complex.I * u * A t w)) z
  let c := siteAmplitude (fun t ↦ Complex.exp (-Complex.I * u * E t)) z
  let g := fun w : ℂ ↦ Complex.exp (-Complex.I * z j * w) * c
  have hf : AnalyticOnNhd ℂ f (ball 0 (R / 2)) := by
    apply analyticOnNhd_integral_of_bound (μ := momentumMeasure D) (B := Real.exp (u * B))
      (f := fun t w ↦ mFourier z t * Complex.exp (-Complex.I * u * A t w)) h.pos
    · exact fun t ↦ ((h.diff t).const_mul _).cexp.const_mul _
    · intro w hw
      exact (mFourier z).continuous.measurable.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (h.measurable w hw)))
    · intro t w hw
      rw [norm_mul, mFourier_norm_apply, one_mul]
      exact h.norm_phase hu t hw
  have hg : AnalyticOnNhd ℂ g (ball 0 (R / 2)) :=
    DifferentiableOn.analyticOnNhd (by unfold g; fun_prop) isOpen_ball
  have he (x : ℝ) : f x = g x := by
    simp only [f, h.real, g, c]
    exact siteAmplitude_shift (fun t ↦ Complex.exp (-Complex.I * u * E t)) z j x
  have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with x hx using by simpa using hx
  have hfg := hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball _ _).isPreconnected
    (mem_ball_self (half_pos h.pos)) (ht.frequently_map _ (fun x _ ↦ he x)
      (Eventually.of_forall (fun _ ↦ trivial)).frequently)
  have h₁ := hfg (show (s : ℂ) * Complex.I ∈ ball (0 : ℂ) (R / 2) by simpa using hs)
  have h₂ : -Complex.I * z j * (s * Complex.I) = ((s * z j : ℝ) : ℂ) := by
    push_cast
    linear_combination -(s : ℂ) * z j * Complex.I_sq
  simpa only [g, h₂, ← Complex.ofReal_exp] using h₁

/-- **The exponential moment in one direction**, for an initially localized
particle. Positive and negative shifts are both allowed. -/
theorem hasSum_exponential {u : ℝ} (hu : 0 ≤ u) {s : ℝ} (hs : |s| < R / 2) :
    HasSum (fun z : Fin D → ℤ ↦ Real.exp (2 * s * z j) *
      ‖siteAmplitude (fun t ↦ Complex.exp (-Complex.I * u * E t)) z‖ ^ 2)
      (∫ t, Real.exp (2 * u * (A t (s * Complex.I)).im) ∂momentumMeasure D) := by
  have hw : (s : ℂ) * Complex.I ∈ ball (0 : ℂ) R := by
    simpa using hs.trans (half_lt_self h.pos)
  have hm : Measurable (fun t ↦ Complex.exp (-Complex.I * u * A t (s * Complex.I))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul (h.measurable _ hw))
  have hsum := hasSum_siteAmplitude (MemLp.of_bound (μ := momentumMeasure D)
    hm.aestronglyMeasurable _ (Eventually.of_forall fun t ↦ h.norm_phase hu t hw))
  have he (t) : ‖Complex.exp (-Complex.I * u * A t (s * Complex.I))‖ ^ 2 =
      Real.exp (2 * u * (A t (s * Complex.I)).im) := by
    rw [Complex.norm_exp, sq, ← Real.exp_add]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_im,
      Complex.neg_im, Complex.I_im, Complex.ofReal_re, Complex.mul_im]
    congr 1
    ring
  simp_rw [he] at hsum
  refine hsum.congr_fun fun z ↦ ?_
  rw [h.siteAmplitude_imaginary hu z hs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- A lower moment bound from any region of momentum with the indicated
growth under the imaginary shift. -/
theorem exponential_ge_of_set {S : Set (UnitAddTorus (Fin D))} (hS : MeasurableSet S)
    {s b : ℝ} (hs : |s| < R)
    (hb : ∀ t ∈ S, b ≤ (A t (s * Complex.I)).im) {u : ℝ} (hu : 0 ≤ u) :
    (momentumMeasure D).real S * Real.exp (2 * u * b) ≤
      ∫ t, Real.exp (2 * u * (A t (s * Complex.I)).im) ∂momentumMeasure D := by
  have hw : (s : ℂ) * Complex.I ∈ ball (0 : ℂ) R := by simpa using hs
  let f := fun t ↦ Real.exp (2 * u * (A t (s * Complex.I)).im)
  have hm : Measurable f := Real.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_im.measurable.comp (h.measurable _ hw)))
  have hi : Integrable f (momentumMeasure D) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (2 * u * B))
      (Eventually.of_forall fun t ↦ ?_)
    have h₀ : (A t 0).im = 0 := by
      simpa only [Complex.ofReal_zero, Complex.ofReal_im] using congrArg Complex.im (h.real t 0)
    have h₁ := (Complex.im_le_norm _).trans (h.bound t _ hw)
    rw [Complex.sub_im, h₀, sub_zero] at h₁
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ (by positivity))
  change _ ≤ ∫ t, f t ∂momentumMeasure D
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hS]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦
    indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) t) hi (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb t ht) (by positivity))
  · rw [indicator_of_notMem ht]
    exact (Real.exp_pos _).le

/-- The real derivative of the analytic continuation is the group velocity. -/
theorem re_deriv {v : UnitAddTorus (Fin D) → ℝ} (hv : IsGroupVelocity E j v) (t) :
    (deriv (A t) 0).re = v t := by
  have hd : HasDerivAt (A t) (deriv (A t) 0) ((0 : ℝ) : ℂ) := by
    simpa using ((h.diff t).differentiableAt (ball_mem_nhds _ h.pos)).hasDerivAt
  have hr := hd.real_of_complex
  simp_rw [h.real, Complex.ofReal_re] at hr
  simpa only [momentumShift_zero, add_zero] using hr.unique (hv.deriv t 0)

/-- A uniform cubic bound after subtracting the group velocity. -/
theorem abs_im_sub_le {v : UnitAddTorus (Fin D) → ℝ} (hv : IsGroupVelocity E j v)
    (t) {s : ℝ} (hs : |s| < R) :
    |(A t (s * Complex.I)).im - s * v t| ≤ 4 * B / R ^ 3 * |s| ^ 3 := by
  rw [← h.re_deriv hv t]
  exact (abs_im_sub_le_cube h.pos (h.diff t) (h.bound t)
    (fun x ↦ by rw [h.real, Complex.ofReal_im]) hs).trans_eq (by ring)

omit h in
/-- The moment bound is governed by the essential upper bound of the speed
and a cubic correction. -/
theorem exponential_le {v : UnitAddTorus (Fin D) → ℝ}
    {V : ℝ} (hV : ∀ᵐ t ∂momentumMeasure D, |v t| ≤ V)
    {u : ℝ} (hu : 0 ≤ u) {s C : ℝ}
    (hc : ∀ t, (A t (s * Complex.I)).im - s * v t ≤ C * |s| ^ 3) :
    (∫ t, Real.exp (2 * u * (A t (s * Complex.I)).im) ∂momentumMeasure D) ≤
      Real.exp (2 * u * (|s| * V + C * |s| ^ 3)) := by
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (integrable_const _) ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  filter_upwards [hV] with t ht
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h₁ := hc t
  have h₂ : s * v t ≤ |s| * V := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  linarith

end IsAnalyticShift

end LGT

end

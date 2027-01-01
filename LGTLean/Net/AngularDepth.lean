/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatBathDepth
import LGTLean.Net.VonMises

/-!
# The activation energy for angular gradients

A first harmonic in each coordinate makes the sublevels of every slice
connected. Consequently the single-coordinate heat bath has the same
communication classes as the continuous energy landscape.
-/

noncomputable section

open Finset Real Filter Topology MeasureTheory

namespace LGT.HeatBath.Landscape

open AngleModel

variable {E : Type*} [DecidableEq E] {A : C(E → Circle, ℝ)} {x y z : E → Circle} {a : ℝ}

/-- After freezing all other variables the potential is a first harmonic
with arbitrary amplitude, phase and additive constant. -/
def FirstHarmonic (A : C(E → Circle, ℝ)) : Prop :=
  ∀ e x, ∃ (c : ℝ) (b : ℂ), ∀ y : Circle, A (Function.update x e y) = c - (b * y).re

private theorem FirstHarmonic.slice (h : FirstHarmonic A) (hx : A x < a) (hy : A y < a)
    (e : E) (he : AgreeOff {e} x y) :
    ∃ s : Set (E → Circle), IsPreconnected s ∧ x ∈ s ∧ y ∈ s ∧ ∀ u ∈ s, A u < a := by
  obtain ⟨c, b, hb⟩ := h e x
  let m := (Circle.exp b.arg)⁻¹
  have hm : UnimodalAt (fun t ↦ -A (Function.update x e t)) m :=
    unimodal_of_harmonic b fun u v h ↦ by rw [hb, hb]; linarith
  let p (t : ℝ) := Function.update x e (Circle.exp t * m)
  have hp : Continuous p := continuous_const.update e (by fun_prop)
  have arc (w : Circle) (hw : A (Function.update x e w) < a) :
      ∃ s : Set (E → Circle), IsPreconnected s ∧ p 0 ∈ s ∧ Function.update x e w ∈ s ∧
        ∀ u ∈ s, A u < a := by
    let t := ((w / m : Circle) : ℂ).arg
    have ht : Circle.exp t * m = w := by unfold t; rw [Circle.exp_arg, div_mul_cancel]
    refine ⟨p '' Set.uIcc 0 t, isPreconnected_uIcc.image p hp.continuousOn,
      ⟨0, Set.left_mem_uIcc, rfl⟩, ⟨t, Set.right_mem_uIcc, by unfold p; rw [ht]⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hle := hm t (abs_le.mp (Complex.abs_arg_le_pi _)) s hs
    rw [ht] at hle
    exact (neg_le_neg_iff.mp hle).trans_lt hw
  have hy' : Function.update x e (y e) = y := by
    funext i
    by_cases hi : i = e
    · simp [hi]
    · rw [Function.update_of_ne hi]
      exact he i (by simpa using hi)
  obtain ⟨s, hs, hs0, hsx, hsa⟩ := arc (x e) (by rwa [Function.update_eq_self])
  obtain ⟨t, ht, ht0, hty, hta⟩ := arc (y e) (by rwa [hy'])
  rw [Function.update_eq_self] at hsx
  rw [hy'] at hty
  exact ⟨s ∪ t, IsPreconnected.union _ hs0 ht0 hs ht, Or.inl hsx, Or.inr hty,
    fun u hu ↦ hu.elim (hsa u) (hta u)⟩

/-- Any discrete passage can be filled in without increasing its height. -/
theorem FirstHarmonic.preconnected (h : FirstHarmonic A) (hr : Reach A a x y) :
    ∃ s : Set (E → Circle), IsPreconnected s ∧ x ∈ s ∧ y ∈ s ∧ ∀ u ∈ s, A u < a := by
  induction hr with
  | refl hx =>
    exact ⟨{x}, isPreconnected_singleton, rfl, rfl, by rintro _ rfl; exact hx⟩
  | @step z y hz hy e he ih =>
    obtain ⟨s, hs, hsx, hsz, hsa⟩ := ih
    obtain ⟨t, ht, htz, hty, hta⟩ := h.slice hz.finish hy e he
    exact ⟨s ∪ t, IsPreconnected.union z hsz htz hs ht, Or.inl hsx, Or.inr hty,
      fun u hu ↦ hu.elim (hsa u) (hta u)⟩


/-- The first sine coefficient can be recovered continuously by taking
the difference at two quarter turns. -/
theorem FirstHarmonic.gradient (h : FirstHarmonic A) : ∃ D, HasAngularGradient A D := by
  let u (e : E) (t : ℝ) : C(E → Circle, ℝ) :=
    ⟨fun x ↦ A (Function.update x e (Circle.exp t * x e)),
      A.continuous.comp (continuous_id.update e (by fun_prop))⟩
  refine ⟨fun e ↦ (1 / 2 : ℝ) • (u e (π / 2) - u e (-(π / 2))), ?_⟩
  intro e x
  obtain ⟨c, b, hb⟩ := h e x
  let d := b * (x e : ℂ)
  have he (t : ℝ) :
      A (Function.update x e (Circle.exp t * x e)) = c - (d.re * cos t - d.im * sin t) := by
    rw [hb, Circle.coe_mul, mul_comm (Circle.exp t : ℂ), ← mul_assoc]
    change c - (d * (Circle.exp t : ℂ)).re = _
    rw [Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  change HasDerivAt _ (1 / 2 * (A (Function.update x e (Circle.exp (π / 2) * x e)) -
    A (Function.update x e (Circle.exp (-(π / 2)) * x e)))) _
  simp only [he]
  apply (((hasDerivAt_cos 0).const_mul d.re).sub
    ((hasDerivAt_sin 0).const_mul d.im)).const_sub c |>.congr_deriv
  simp
  ring

/-- Tests which are constant on every connected piece of an action level.
Gauge invariance follows if gauge orbits are connected and preserve the action. -/
def levelTests (A : C(E → Circle, ℝ)) : Set C(E → Circle, ℝ) :=
  {f | ∀ s : Set (E → Circle), IsPreconnected s → ∀ x ∈ s, ∀ y ∈ s,
    (∀ u ∈ s, A u = A x) → f x = f y}

omit [DecidableEq E] in
theorem action_mem_levelTests : A ∈ levelTests A :=
  fun _ _ _ _ y hy h ↦ (h y hy).symm

omit [DecidableEq E] in
theorem levelTests_add_const (f : C(E → Circle, ℝ)) (hf : f ∈ levelTests A) (c : ℝ) :
    ContinuousMap.const _ c + f ∈ levelTests A :=
  fun s hs x hx y hy he ↦ congrArg (c + ·) (hf s hs x hx y hy he)

private theorem trial_of_cut [Finite E] {D : E → C(E → Circle, ℝ)} (hd : HasAngularGradient A D)
    {b c : ℝ} (hcb : c < b) (hba : b < a) (hz : A z < c) (hn : ¬Reach A a z x) :
    ∃ f ∈ levelTests A, ∃ J, HasAngularGradient f J ∧ f x < f z ∧
      ∀ e y, A y < c → J e y = 0 := by
  classical
  let g (t : ℝ) := Real.smoothTransition ((b - t) / (b - c))
  have hg : ContDiff ℝ 1 g :=
    (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)
  have hg' (t : ℝ) (ht : t < c) : g t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (sub_pos.mpr hcb)]
    linarith
  have hg₀ (t : ℝ) (ht : b < t) : g t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (sub_nonneg.mpr hcb.le))
  have hz' (t : ℝ) (ht : t < c) : deriv g t = 0 := by
    have he : g =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with y hy
      exact hg' y hy
    simp [he.deriv_eq]
  have hz₀ (t : ℝ) (ht : b < t) : deriv g t = 0 := by
    have he : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact hg₀ y hy
    simp [he.deriv_eq]
  let k (u : E → Circle) : ℝ := if Reach A a z u then 1 else 0
  let f (u : E → Circle) := k u * g (A u)
  let v (u : E → Circle) := k u * deriv g (A u)
  have hl (u : E → Circle) :
      ∀ᶠ y in 𝓝 u, f y = k u * g (A y) ∧ v y = k u * deriv g (A y) := by
    rcases lt_or_ge (A u) a with hu | hu
    · by_cases hr : Reach A a z u
      · filter_upwards [(isOpen_reach A a z).mem_nhds hr] with y hy
        change Reach A a z y at hy
        simp [f, v, k, hr, hy]
      · filter_upwards [(isOpen_not_reach A a z).mem_nhds ⟨hu, hr⟩] with y hy
        simp [f, v, k, hr, hy.2]
    · filter_upwards [A.continuous.continuousAt.eventually
        (Ioi_mem_nhds (hba.trans_le hu))] with y hy
      simp [f, v, hg₀ _ hy, hz₀ _ hy]
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun u ↦
    (continuous_const.mul (hg.continuous.comp A.continuous)).continuousAt.congr
      ((hl u).mono fun _ h ↦ h.1.symm)
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun u ↦
    (continuous_const.mul ((hg.continuous_deriv le_rfl).comp A.continuous)).continuousAt.congr
      ((hl u).mono fun _ h ↦ h.2.symm)
  refine ⟨⟨f, hf⟩, ?_, fun e ↦ ⟨v, hv⟩ * D e, ?_, ?_, ?_⟩
  · intro s hs u hu w hw he
    have hr : Reach A a z u ↔ Reach A a z w := by
      have h (h : A u < a) := reach_of_preconnected hs
        (fun y hy ↦ (he y hy).trans_lt h) hu hw
      exact ⟨fun p ↦ p.trans (h p.finish), fun p ↦
        p.trans (h ((he w hw).symm.trans_lt p.finish)).symm⟩
    simp [f, k, he w hw, hr]
  · intro e u
    let p (t : ℝ) := Function.update u e (Circle.exp t * u e)
    have hp : Continuous p := continuous_const.update _ (by fun_prop)
    have hp0 : p 0 = u := by simp [p]
    have h := (((hg.differentiable one_ne_zero) _).hasDerivAt.comp _ (hd e u)).const_mul (k u)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change k u * (deriv g (A (p 0)) * D e u) = v u * D e u
      rw [hp0, ← mul_assoc]
    · have hh : Tendsto p (𝓝 0) (𝓝 u) := hp0 ▸ hp.continuousAt (x := 0)
      exact (hh.eventually (hl u)).mono fun _ h ↦ h.1
  · have hr : Reach A a z z := .refl (by linarith)
    simp [f, k, hn, hr, hg' _ hz]
  · intro e y hy
    simp [v, hz' _ hy]


/-- Two low-action values are separated by a differentiable test whose
gradient vanishes below a higher level. For negative requested excess
one can simply use the action itself. -/
theorem FirstHarmonic.trial [Finite E] (h : FirstHarmonic A)
    (hz : ∀ y, A z ≤ A y) (hn : ∃ y, A z < A y) {d : ℝ} (hd : d < depth A z) :
    ∃ f ∈ levelTests A, ∃ (J : E → C(E → Circle, ℝ)) (x y : E → Circle) (b : ℝ),
      HasAngularGradient f J ∧ A x < b ∧ A y < b ∧ f x < f y ∧
      ∀ e u, A u < b + d → J e u = 0 := by
  obtain ⟨D, hD⟩ := h.gradient
  by_cases h₀ : d < 0
  · obtain ⟨y, hy⟩ := hn
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hy (show A z < A z - d by linarith))
    obtain ⟨x, hx⟩ := intermediate_value_univ z y A.continuous
      (show t ∈ Set.Icc (A z) (A y) from ⟨ht.le, (lt_min_iff.mp ht').1.le⟩)
    refine ⟨A, action_mem_levelTests, D, z, x, A z - d, hD, by linarith,
      hx.trans_lt (lt_min_iff.mp ht').2, ht.trans_eq hx.symm, ?_⟩
    intro e u hu
    exact False.elim ((hz u).not_gt (by linarith))
  have hn : ¬Passes A z d := fun h ↦ hd.not_ge ((depth_spec A z).2 h)
  unfold Passes at hn
  push Not at hn
  obtain ⟨x, a, ha, hn⟩ := hn
  obtain ⟨b, hb, hb'⟩ := exists_between (show A x < a - d by linarith)
  obtain ⟨t, ht, ht'⟩ := exists_between (show b + d < a by linarith)
  obtain ⟨f, hf, J, hJ, he, hu⟩ := trial_of_cut hD ht ht'
    (show A z < b + d by linarith only [hz x, hb, h₀]) hn
  exact ⟨f, hf, J, x, z, b, hJ, hb, (hz x).trans_lt hb, he, hu⟩

variable [Fintype E] (ν : Measure Circle) [IsProbabilityMeasure ν]

omit [DecidableEq E] in
private theorem sq_le_of_low {β c : ℝ} {W : Weight E Circle}
    (hβ : 0 ≤ β) (hw : Law A β c W) {f : C(E → Circle, ℝ)} (hf : ∀ u, A u < a → f u = 0) :
    W.sq (fun _ ↦ ν) f ≤ ‖f‖ ^ 2 * Real.exp (β * (c - a)) := by
  let μ := fun _ : E ↦ ν
  let u := ContinuousMap.const (E → Circle) (‖f‖ ^ 2 * Real.exp (β * (c - a)))
  have hu : mean μ u = ‖f‖ ^ 2 * Real.exp (β * (c - a)) := by
    change (∫ _ : E → Circle, ‖f‖ ^ 2 * Real.exp (β * (c - a)) ∂Measure.pi μ) = _
    simp
  refine (mean_mono μ (b := u) ?_).trans_eq hu
  intro x
  change W.val x * (f x) ^ 2 ≤ ‖f‖ ^ 2 * Real.exp (β * (c - a))
  rcases lt_or_ge (A x) a with hx | hx
  · rw [hf x hx, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  rw [mul_comm (W.val x), hw]
  exact mul_le_mul (sq_le_sq.mpr (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f)] using f.norm_coe_le_norm x))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hx _) hβ))
    (by positivity) (sq_nonneg _)


variable [ν.IsHaarMeasure]

/-- Analytic criterion for an angular activation law. Tests in `U` detect
all smaller barriers. All larger exponents give log-Sobolev bounds for
arbitrary tests. -/
structure GradientBounds (ν : Measure Circle) [IsProbabilityMeasure ν]
    (A : C(E → Circle, ℝ)) (U : Set C(E → Circle, ℝ)) (D : ℝ) : Prop where
  trial : ∀ {d : ℝ}, d < D →
    ∃ f ∈ U, ∃ (J : E → C(E → Circle, ℝ)) (x y : E → Circle) (b : ℝ),
      HasAngularGradient f J ∧ A x < b ∧ A y < b ∧ f x < f y ∧
      ∀ e u, A u < b + d → J e u = 0
  lower : ∀ {d : ℝ}, D < d →
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E Circle}, Law A β c W →
      ∀ S, (C * Real.exp (β * d))⁻¹ ∈ W.gradientEntropyRates ν S

theorem GradientBounds.gradientGap_spec {U : Set C(E → Circle, ℝ)} {D : ℝ}
    (h : GradientBounds ν A U D) {S : Set C(E → Circle, ℝ)} (hS : U ⊆ S)
    (W : Weight E Circle) : IsGreatest (W.gradientRates ν S) (W.gradientGap ν S) := by
  obtain ⟨f, hf, J, x, y, _, hJ, _, _, he, _⟩ := h.trial (sub_one_lt D)
  exact W.gradientGap_spec ν (hS hf) hJ (W.energy_pos_of_ne _ (by simp) he.ne)

/-- The barrier test controls all admissible gradient rates. -/
theorem GradientBounds.gradient_upper {U : Set C(E → Circle, ℝ)} {D d : ℝ}
    (h : GradientBounds ν A U D) (hd : d < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E Circle}, Law A β c W →
      ∀ {S : Set C(E → Circle, ℝ)}, U ⊆ S →
        ∀ δ ∈ W.gradientRates ν S, δ ≤ (C * Real.exp (β * d))⁻¹ := by
  let μ := fun _ : E ↦ ν
  obtain ⟨f, hf, J, x, y, b, hJ, hx, hy, he, hlow⟩ := h.trial hd
  obtain ⟨K, hK, hge⟩ := energy_ge μ hx hy he
  let L := (∑ e, ‖J e‖ ^ 2) + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨K / L, by positivity, ?_⟩
  intro β c hβ W hw S hS δ hδ
  have hu : ∑ e, W.sq μ (J e) ≤ L * Real.exp (β * (c - (b + d))) := by
    refine (sum_le_sum fun e _ ↦ sq_le_of_low ν hβ hw (hlow e)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hv := hge hβ hw
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by positivity) hv)
  refine (hδ f (hS hf) J hJ).trans (hu.trans ?_)
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hv
  rw [mul_mul_mul_comm, ← Real.exp_add, show β * (c - (b + d)) + β * d = β * (c - b) by ring,
    mul_div_cancel₀ _ hL.ne']

omit [Fintype E] in
/-- A first-harmonic action gives a von Mises conditional law at any
coupling, with arbitrary additive offset. -/
theorem FirstHarmonic.conditional {β c : ℝ} {W : Weight E Circle}
    (h : FirstHarmonic A) (hw : Law A β c W) (e : E) (x : E → Circle) :
    ∃ (c' : ℝ) (b : ℂ), ∀ y : Circle,
      W.val (Function.update x e y) = Real.exp (c' + (b * y).re) := by
  obtain ⟨t, b, hb⟩ := h e x
  refine ⟨β * (c - t), β * b, fun y ↦ ?_⟩
  rw [hw, hb, mul_assoc (β : ℂ), Complex.re_ofReal_mul]
  congr 1
  ring

omit [Fintype E] in
theorem FirstHarmonic.mode {β c : ℝ} {W : Weight E Circle}
    (h : FirstHarmonic A) (hw : Law A β c W) (e : E) (x : E → Circle) :
    ∃ z, UnimodalAt (fun t ↦ W.val (Function.update x e t)) z := by
  obtain ⟨c', a, ha⟩ := h.conditional hw e x
  refine ⟨_, unimodal_of_harmonic a ?_⟩
  intro t s hs
  rw [ha, ha, Real.exp_le_exp]
  exact add_le_add le_rfl hs

/-- Transfer a heat-bath Poincaré bound with no dependence on the
amplitudes, the number of sites or the temperature. -/
theorem FirstHarmonic.poincare {β c K : ℝ} {W : Weight E Circle}
    (h : FirstHarmonic A) (hw : Law A β c W) (hK : 0 ≤ K)
    (hp : W.Poincare (fun _ ↦ ν) univ K)
    {f : C(E → Circle, ℝ)} {J : E → C(E → Circle, ℝ)} (hJ : HasAngularGradient f J) :
    W.energy (fun _ ↦ ν) univ f ≤
      2 * π ^ 2 * K * ∑ e, W.sq (fun _ ↦ ν) (J e) := by
  refine (hp f).trans (le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun e _ ↦ W.energy_le_of_unimodal ν e (h.mode hw e) hJ)) hK) ?_)
  rw [← mul_sum]
  exact le_of_eq (by ring)

/-- Transfer approximate tensorization to the angular log-Sobolev
inequality by the uniform von Mises estimate. -/
theorem FirstHarmonic.logSobolev {β c K : ℝ} {W : Weight E Circle}
    (h : FirstHarmonic A) (hw : Law A β c W) (hK : 0 ≤ K)
    (ht : W.Tensorizes (fun _ ↦ ν) univ K)
    {f : C(E → Circle, ℝ)} {J : E → C(E → Circle, ℝ)} (hJ : HasAngularGradient f J) :
    W.entropyOf (fun _ ↦ ν) univ (f ^ 2) ≤
      K * 125760 * ∑ e, W.sq (fun _ ↦ ν) (J e) := by
  have hf : 0 ≤ f ^ 2 := fun x ↦ sq_nonneg (f x)
  refine (ht.entropyOf_le hf).trans (le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun e _ ↦ W.entropyOf_le_of_harmonic ν e (h.conditional hw e) hJ)) hK) ?_)
  rw [← mul_sum, mul_assoc]

/-- Lower bound for the angular log-Sobolev rate by transfer from
conditional entropies. -/
theorem FirstHarmonic.gradient_lower (h : FirstHarmonic A)
    {d : ℝ} (hd : depth A z < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E Circle}, Law A β c W →
      ∀ S, (C * Real.exp (β * d))⁻¹ ∈ W.gradientEntropyRates ν S := by
  obtain ⟨K, hK, ht⟩ := Passes.tensorizes (fun _ ↦ ν) (depth_spec A z).1 hd
  refine ⟨K * 125760, by positivity, ?_⟩
  intro β c hβ W hw S f _ J hJ
  rw [inv_mul_le_iff₀ (by positivity)]
  rw [mul_right_comm K 125760]
  exact h.logSobolev ν hw (by positivity) (ht hβ hw) hJ

theorem FirstHarmonic.gradientGap_spec (h : FirstHarmonic A)
    (hn : ∃ y, A z < A y) {S : Set C(E → Circle, ℝ)} (hS : levelTests A ⊆ S)
    (W : Weight E Circle) : IsGreatest (W.gradientRates ν S) (W.gradientGap ν S) := by
  obtain ⟨y, hy⟩ := hn
  obtain ⟨D, hd⟩ := h.gradient
  exact W.gradientGap_spec ν (hS action_mem_levelTests) hd
    (W.energy_pos_of_ne _ (by simp) hy.ne)

variable {ι : Type*} {l : Filter ι} {β : ι → ℝ} {W : ι → Weight E Circle}
  {S : ι → Set C(E → Circle, ℝ)}

/-- Fixed-volume Arrhenius law for the angular Poincaré gap. The test
class may depend on temperature and may enforce a connected symmetry. -/
theorem GradientBounds.tendsto_log_gradient_gap {U : Set C(E → Circle, ℝ)}
    {D : ℝ} (h : GradientBounds ν A U D) (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i))
    (hS : ∀ᶠ i in l, U ⊆ S i) :
    Tendsto (fun i ↦ Real.log ((W i).gradientGap ν (S i)) / β i) l (𝓝 (-D)) := by
  refine tendsto_log_of_exp_bounds hb ?_ ?_
  · intro d hd
    obtain ⟨C, hc, hl⟩ := h.lower hd
    refine ⟨C, hc, ?_⟩
    filter_upwards [hw, hS, hb.eventually (eventually_ge_atTop 0)] with i hi hs hp
    obtain ⟨c, hi⟩ := hi
    have hr := Weight.gradientRates_of_entropy (fun _ _ _ ↦ Set.mem_univ _)
      (hl hp hi Set.univ)
    have hg := h.gradientGap_spec ν hs (W i)
    have hle := hg.2 (show 2 * (C * Real.exp (β i * d))⁻¹ ∈ (W i).gradientRates ν (S i)
      from fun f _ ↦ hr f (Set.mem_univ _))
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans hle
  · intro d hd
    obtain ⟨C, hc, hu⟩ := h.gradient_upper ν hd
    refine ⟨C, hc, ?_⟩
    filter_upwards [hw, hS, hb.eventually (eventually_ge_atTop 0)] with i hi hs hp
    obtain ⟨c, hi⟩ := hi
    exact hu hp hi hs _ (h.gradientGap_spec ν hs (W i)).1

/-- The same activation energy controls the optimal log-Sobolev rate in
the convention with one squared angular derivative per coordinate. -/
theorem GradientBounds.tendsto_log_gradient_entropy {U : Set C(E → Circle, ℝ)}
    {D : ℝ} (h : GradientBounds ν A U D) (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i))
    (hS : ∀ᶠ i in l, U ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    Tendsto (fun i ↦ Real.log ((W i).gradientEntropyRate ν (S i)) / β i)
      l (𝓝 (-D)) := by
  refine tendsto_log_of_exp_bounds hb ?_ ?_
  · intro d hd
    obtain ⟨C, hc, hl⟩ := h.lower hd
    refine ⟨C, hc, ?_⟩
    filter_upwards [hw, hS, hs, hb.eventually (eventually_ge_atTop 0)] with i hi hsi ha hp
    obtain ⟨c, hi⟩ := hi
    exact (Weight.gradientEntropyRate_spec ha (h.gradientGap_spec ν hsi (W i))).1.2
      (hl hp hi (S i))
  · intro d hd
    obtain ⟨C, hc, hu⟩ := h.gradient_upper ν hd
    refine ⟨C, hc, ?_⟩
    filter_upwards [hw, hS, hs, hb.eventually (eventually_ge_atTop 0)] with i hi hsi ha hp
    obtain ⟨c, hi⟩ := hi
    have hg := h.gradientGap_spec ν hsi (W i)
    have hle := (Weight.gradientEntropyRate_spec ha hg).2.trans (hu hp hi hsi _ hg.1)
    linarith only [hle, show 0 < (C * Real.exp (β i * d))⁻¹ by positivity]

/-- First harmonics meet the criterion at the single-coordinate depth. -/
theorem FirstHarmonic.gradientBounds (h : FirstHarmonic A)
    (hz : ∀ y, A z ≤ A y) (hn : ∃ y, A z < A y) :
    GradientBounds ν A (levelTests A) (depth A z) where
  trial := fun hd ↦ h.trial hz hn hd
  lower := fun hd ↦ h.gradient_lower ν hd

/-- A barrier gives an upper bound for every admissible gradient rate,
including on any test class containing all the level-component tests. -/
theorem FirstHarmonic.gradient_upper (h : FirstHarmonic A)
    (hz : ∀ y, A z ≤ A y) (hn : ∃ y, A z < A y) {d : ℝ} (hd : d < depth A z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E Circle}, Law A β c W →
      ∀ {S : Set C(E → Circle, ℝ)}, levelTests A ⊆ S →
        ∀ δ ∈ W.gradientRates ν S, δ ≤ (C * Real.exp (β * d))⁻¹ :=
  (h.gradientBounds ν hz hn).gradient_upper ν hd

/-- Fixed-volume Arrhenius law for the angular Poincaré gap. The test
class may depend on temperature and may enforce a connected symmetry. -/
theorem FirstHarmonic.tendsto_log_gradient_gap (h : FirstHarmonic A)
    (hz : ∀ y, A z ≤ A y) (hn : ∃ y, A z < A y) (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i))
    (hS : ∀ᶠ i in l, levelTests A ⊆ S i) :
    Tendsto (fun i ↦ Real.log ((W i).gradientGap ν (S i)) / β i) l (𝓝 (-depth A z)) :=
  (h.gradientBounds ν hz hn).tendsto_log_gradient_gap ν hb hw hS

/-- The same activation energy controls the optimal log-Sobolev rate in
the convention with one squared angular derivative per coordinate. -/
theorem FirstHarmonic.tendsto_log_gradient_entropy (h : FirstHarmonic A)
    (hz : ∀ y, A z ≤ A y) (hn : ∃ y, A z < A y) (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i))
    (hS : ∀ᶠ i in l, levelTests A ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    Tendsto (fun i ↦ Real.log ((W i).gradientEntropyRate ν (S i)) / β i)
      l (𝓝 (-depth A z)) :=
  (h.gradientBounds ν hz hn).tendsto_log_gradient_entropy ν hb hw hS hs

end LGT.HeatBath.Landscape

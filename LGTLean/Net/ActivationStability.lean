/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AngularDepth

/-!
# Stability of activation energies

The positive density may depend on the coupling in an arbitrary way.
After a scalar renormalization its logarithm divided by the coupling
must converge uniformly to the negative action. This suffices for
the exact logarithmic asymptotics of the jump and angular rates.
The two dynamics can have different activation energies.
-/

noncomputable section

open Finset Real Filter Topology MeasureTheory

namespace LGT.HeatBath

variable {E G ι : Type*} [TopologicalSpace G] {l : Filter ι} {β : ι → ℝ}

namespace Landscape

/-- Uniform agreement at exponential scale, modulo normalization.
The additive shift may vary with both the index and the tolerance. -/
def Scales (A : C(E → G, ℝ)) (β : ι → ℝ) (W : ι → Weight E G) (l : Filter ι) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ∃ c : ℝ, ∀ x, exp (β i * (c - A x)) ≤ (W i).val x ∧
    (W i).val x ≤ exp (β i * ε) * exp (β i * (c - A x))

/-- The reference law, including a free shift of the action. -/
def gibbs (A : C(E → G, ℝ)) (β c : ℝ) : Weight E G where
  val := ⟨fun x ↦ exp (β * (c - A x)), by fun_prop⟩
  pos _ := exp_pos _

variable {A : C(E → G, ℝ)} {W : ι → Weight E G}

theorem Scales.of_bounded (hb : Tendsto β l atTop) {C : ℝ}
    (hw : ∀ᶠ i in l, ∃ c : ℝ, ∀ x, exp (β i * (c - A x)) ≤ (W i).val x ∧
      (W i).val x ≤ C * exp (β i * (c - A x))) : Scales A β W l := by
  intro ε hε
  filter_upwards [hw, hb.eventually (eventually_ge_atTop (C / ε))] with i hi hp
  obtain ⟨c, hc⟩ := hi
  have hC := ((div_le_iff₀ hε).mp hp).trans
    ((lt_add_one _).le.trans (Real.add_one_le_exp _))
  exact ⟨c, fun x ↦ ⟨(hc x).1,
    (hc x).2.trans (mul_le_mul_of_nonneg_right hC (exp_pos _).le)⟩⟩

theorem Scales.of_law (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i)) : Scales A β W l := by
  apply Scales.of_bounded hb (C := 1)
  filter_upwards [hw] with i hi
  obtain ⟨c, hc⟩ := hi
  exact ⟨c, fun x ↦ by simp only [hc x, one_mul, le_refl, and_self]⟩

theorem Scales.compare (h : Scales A β W l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ c U, Law A (β i) c U ∧ (∀ x, U.val x ≤ 1 * (W i).val x) ∧
      ∀ x, (W i).val x ≤ exp (β i * ε) * U.val x := by
  filter_upwards [h ε hε] with i hi
  obtain ⟨c, hc⟩ := hi
  exact ⟨c, gibbs A (β i) c, fun _ ↦ rfl,
    fun x ↦ by rw [one_mul]; exact (hc x).1, fun x ↦ (hc x).2⟩

end Landscape

variable [DecidableEq E] [Fintype E]

section Compact

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {μ : E → Measure G} [∀ e, IsProbabilityMeasure (μ e)]

/-- Comparing the two densities in both directions costs one oscillation
ratio in approximate tensorization. -/
theorem Weight.Tensorizes.compare {U W : Weight E G} {B : Finset E} {K : ℝ}
    (h : U.Tensorizes μ B K) (hK : 0 ≤ K) {b c : ℝ} (hb : 0 ≤ b)
    (h₁ : ∀ x, W.val x ≤ b * U.val x) (h₂ : ∀ x, U.val x ≤ c * W.val x) :
    W.Tensorizes μ B (b * c * K) := by
  intro F
  have he := sum_le_sum (s := B) fun e _ ↦ U.entropy_le_mul μ F h₂ {e}
  rw [← mul_sum] at he
  refine (W.entropy_le_mul μ F h₁ B).trans ?_
  calc b * U.entropy μ B F
      ≤ b * (K * (c * ∑ e ∈ B, W.entropy μ {e} F)) :=
        mul_le_mul_of_nonneg_left ((h F).trans (mul_le_mul_of_nonneg_left he hK)) hb
    _ = _ := by ring

namespace Landscape

variable (μ) [(Measure.pi μ).IsOpenPosMeasure] {A : C(E → G, ℝ)} {z : E → G}
  {W : ι → Weight E G} {D d : ℝ}

theorem Scales.tensorizes (h : Scales A β W l) (hb : Tendsto β l atTop)
    (hp : Passes A z D) (hd : D < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, (W i).Tensorizes μ univ (C * exp (β i * d)) := by
  obtain ⟨a, ha, had⟩ := exists_between hd
  obtain ⟨C, hc, ht⟩ := hp.tensorizes μ ha
  refine ⟨C, hc, ?_⟩
  filter_upwards [h.compare (sub_pos.mpr had), hb.eventually (eventually_ge_atTop 0)]
    with i hi hβ
  obtain ⟨c, U, hu, h₁, h₂⟩ := hi
  have h' := (ht hβ hu).compare (by positivity) (exp_pos _).le h₂ h₁
  rwa [mul_one, mul_left_comm, ← exp_add, ← mul_add, sub_add_cancel] at h'

variable [One G] [Nonempty E] [Nontrivial G]

theorem Scales.gap_upper (h : Scales A β W l) (hb : Tendsto β l atTop)
    (hz : ∀ y, A z ≤ A y) (hd : d < depth A z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, (W i).gapL2 μ ≤ (C * exp (β i * d))⁻¹ := by
  obtain ⟨a, hda, ha⟩ := exists_between hd
  obtain ⟨C, hc, hu⟩ := poincare_ge μ hz ha
  obtain ⟨K, hk, ht⟩ := h.tensorizes μ hb (depth_spec A z).1 (lt_add_one _)
  refine ⟨C, hc, ?_⟩
  filter_upwards [ht, h.compare (sub_pos.mpr hda), hb.eventually (eventually_ge_atTop 0)]
    with i hi hw hβ
  obtain ⟨c, U, hl, h₁, h₂⟩ := hw
  have hg := (hi.poincare (by positivity)).gapL2_spec_of_fullSupport.2.1
  have h' := hu hβ hl ((Weight.poincare_of_isGappedOperator hg).compare
    (inv_pos.mpr hg.gap_pos).le zero_le_one h₁ h₂)
  rw [one_mul, ← div_le_iff₀' (exp_pos _), mul_div_assoc, ← exp_sub, ← mul_sub,
    sub_sub_cancel] at h'
  simpa using (inv_le_inv₀ (inv_pos.mpr hg.gap_pos) (by positivity)).mpr h'

/-- Stability of the complex spectral gap, tensorization and modified
log-Sobolev exponents under subexponential perturbations. -/
theorem Scales.tendsto_log_jump_rates (h : Scales A β W l) (hb : Tendsto β l atTop)
    (hz : ∀ y, A z ≤ A y) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun i ↦ log ((W i).gapL2 μ) / β i) l (𝓝 (-depth A z)) ∧
    Tendsto (fun i ↦ log ((W i).entropyRate μ univ θ) / β i) l (𝓝 (-depth A z)) := by
  have ht := fun {a} (ha : depth A z < a) ↦ h.tensorizes μ hb (depth_spec A z).1 ha
  refine ⟨tendsto_log_of_exp_bounds hb ?_ (fun _ ↦ h.gap_upper μ hb hz),
    tendsto_log_of_exp_bounds hb ?_ ?_⟩
  · intro d hd
    obtain ⟨C, hc, hs⟩ := ht hd
    exact ⟨C, hc, hs.mono fun i hi ↦
      (hi.poincare (by positivity)).gapL2_spec_of_fullSupport.2.2.1⟩
  · intro d hd
    obtain ⟨C, hc, hs⟩ := ht hd
    exact ⟨C, hc, hs.mono fun i hi ↦ (hi.entropyRate_spec (by positivity) hθ).2.1⟩
  · intro d hd
    obtain ⟨C, hc, hu⟩ := h.gap_upper μ hb hz hd
    obtain ⟨K, hk, hs⟩ := ht (lt_add_one _)
    refine ⟨C / (1 + θ), by positivity, ?_⟩
    filter_upwards [hu, hs] with i hi ht'
    refine (ht'.entropyRate_spec (by positivity) hθ).2.2.trans
      ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_)
    field_simp

end Landscape

end Compact

section Angular

variable {ν : Measure Circle} [IsProbabilityMeasure ν] {U W : Weight E Circle}
  {S : Set C(E → Circle, ℝ)} {b c ρ : ℝ}

omit [DecidableEq E] in
private theorem gradient_compare (hρ : 0 ≤ ρ) (hb : 0 < b) (hc : 0 < c)
    (h₂ : ∀ x, U.val x ≤ c * W.val x) {X Y : ℝ} (h₁ : X ≤ b * Y)
    {J : E → C(E → Circle, ℝ)} (hr : ρ * Y ≤ ∑ e, U.sq (fun _ ↦ ν) (J e)) :
    ρ / (b * c) * X ≤ ∑ e, W.sq (fun _ ↦ ν) (J e) := by
  have he := sum_le_sum (s := univ) fun e _ ↦ U.sq_le_mul (fun _ ↦ ν) h₂ (J e)
  rw [← mul_sum] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (b * c), mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ hρ).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left (hr.trans he) hb.le))

theorem Weight.gradientRates_compare (h : ρ ∈ U.gradientRates ν S) (hρ : 0 ≤ ρ)
    (hb : 0 < b) (hc : 0 < c)
    (h₁ : ∀ x, W.val x ≤ b * U.val x) (h₂ : ∀ x, U.val x ≤ c * W.val x) :
    ρ / (b * c) ∈ W.gradientRates ν S := fun f hf J hJ ↦
  gradient_compare hρ hb hc h₂ (W.energy_le_mul _ h₁ univ f) (h f hf J hJ)

theorem Weight.gradientEntropyRates_compare (h : ρ ∈ U.gradientEntropyRates ν S) (hρ : 0 ≤ ρ)
    (hb : 0 < b) (hc : 0 < c)
    (h₁ : ∀ x, W.val x ≤ b * U.val x) (h₂ : ∀ x, U.val x ≤ c * W.val x) :
    ρ / (b * c) ∈ W.gradientEntropyRates ν S := fun f hf J hJ ↦
  gradient_compare hρ hb hc h₂ (W.entropyOf_le_mul _ h₁ univ
    (show 0 ≤ f ^ 2 from fun x ↦ _root_.sq_nonneg (f x))) (h f hf J hJ)

/-- Multiplying the whole density by a positive scalar preserves both
angular rates on every class of tests. The optimizers need not exist. -/
theorem Weight.angular_rates_eq_of_scale (ν : Measure Circle) [IsProbabilityMeasure ν]
    (S : Set C(E → Circle, ℝ)) (hc : 0 < c) (h : ∀ x, U.val x = c * W.val x) :
    U.gradientGap ν S = W.gradientGap ν S ∧
    U.gradientEntropyRate ν S = W.gradientEntropyRate ν S := by
  let μ : E → Measure Circle := fun _ ↦ ν
  have h₁ (x) : U.val x ≤ c * W.val x := (h x).le
  have h₂ (x) : W.val x ≤ c⁻¹ * U.val x := by rw [h, inv_mul_cancel_left₀ hc.ne']
  have hs (f : C(E → Circle, ℝ)) : U.sq μ f = c * W.sq μ f :=
    le_antisymm (U.sq_le_mul μ h₁ f) ((le_inv_mul_iff₀ hc).mp (W.sq_le_mul μ h₂ f))
  have ha (f : C(E → Circle, ℝ)) : U.energy μ univ f = c * W.energy μ univ f :=
    le_antisymm (U.energy_le_mul μ h₁ _ f)
      ((le_inv_mul_iff₀ hc).mp (W.energy_le_mul μ h₂ _ f))
  have he (f : C(E → Circle, ℝ)) :
      U.entropyOf μ univ (f ^ 2) = c * W.entropyOf μ univ (f ^ 2) := by
    have hp : 0 ≤ f ^ 2 := fun x ↦ _root_.sq_nonneg (f x)
    exact le_antisymm (U.entropyOf_le_mul μ h₁ _ hp)
      ((le_inv_mul_iff₀ hc).mp (W.entropyOf_le_mul μ h₂ _ hp))
  have eq (ρ X : ℝ) (J : E → C(E → Circle, ℝ)) :
      ρ * (c * X) ≤ ∑ e, U.sq μ (J e) ↔ ρ * X ≤ ∑ e, W.sq μ (J e) := by
    rw [sum_congr rfl (fun e _ ↦ hs (J e)), ← mul_sum, mul_left_comm]
    exact mul_le_mul_iff_right₀ hc
  unfold μ at ha he eq
  constructor
  · apply congrArg sSup
    ext ρ
    simp only [gradientRates, Set.mem_ofPred_eq, ha, eq]
  · apply congrArg sSup
    ext ρ
    simp only [gradientEntropyRates, Set.mem_ofPred_eq, he, eq]

end Angular

namespace Landscape

variable (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  {A : C(E → Circle, ℝ)} {U : Set C(E → Circle, ℝ)} {D d : ℝ}
  {W : ι → Weight E Circle} {S : ι → Set C(E → Circle, ℝ)}

omit [ν.IsHaarMeasure] in
theorem Scales.gradient_lower (h : Scales A β W l) (hb : Tendsto β l atTop)
    (hg : GradientBounds ν A U D) (hd : D < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      (C * exp (β i * d))⁻¹ ∈ (W i).gradientEntropyRates ν Set.univ := by
  obtain ⟨a, ha, had⟩ := exists_between hd
  obtain ⟨C, hc, ht⟩ := hg.lower ha
  refine ⟨C, hc, ?_⟩
  filter_upwards [h.compare (sub_pos.mpr had), hb.eventually (eventually_ge_atTop 0)]
    with i hi hβ
  obtain ⟨c, V, hu, h₁, h₂⟩ := hi
  have h' := Weight.gradientEntropyRates_compare (ht hβ hu Set.univ) (by positivity)
    (exp_pos _) one_pos h₂ h₁
  rwa [mul_one, div_eq_mul_inv, ← mul_inv, mul_assoc, ← exp_add, ← mul_add,
    add_sub_cancel] at h'

theorem Scales.gradient_upper (h : Scales A β W l) (hb : Tendsto β l atTop)
    (hg : GradientBounds ν A U D) (hS : ∀ᶠ i in l, U ⊆ S i) (hd : d < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, (W i).gradientGap ν (S i) ≤ (C * exp (β i * d))⁻¹ := by
  obtain ⟨a, hda, ha⟩ := exists_between hd
  obtain ⟨C, hc, hu⟩ := hg.gradient_upper ν ha
  refine ⟨C, hc, ?_⟩
  filter_upwards [hS, h.compare (sub_pos.mpr hda), hb.eventually (eventually_ge_atTop 0)]
    with i hi hw hβ
  obtain ⟨c, V, hl, h₁, h₂⟩ := hw
  rcases le_total ((W i).gradientGap ν (S i)) 0 with hp | hp
  · exact hp.trans (by positivity)
  have h' := hu hβ hl hi _ (Weight.gradientRates_compare
    (hg.gradientGap_spec ν hi (W i)).1 hp one_pos (exp_pos _) h₁ h₂)
  rwa [one_mul, div_le_iff₀ (exp_pos _), mul_comm _ (exp _), ← div_eq_mul_inv,
    ← inv_div, mul_div_assoc, ← exp_sub, ← mul_sub, sub_sub_cancel] at h'

/-- Both angular exponents are stable, also on varying symmetry sectors. -/
theorem Scales.tendsto_log_angular_rates (h : Scales A β W l) (hb : Tendsto β l atTop)
    (hg : GradientBounds ν A U D) (hS : ∀ᶠ i in l, U ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    Tendsto (fun i ↦ log ((W i).gradientGap ν (S i)) / β i) l (𝓝 (-D)) ∧
    Tendsto (fun i ↦ log ((W i).gradientEntropyRate ν (S i)) / β i) l (𝓝 (-D)) := by
  refine ⟨tendsto_log_of_exp_bounds hb ?_ (fun _ ↦ h.gradient_upper ν hb hg hS),
    tendsto_log_of_exp_bounds hb ?_ ?_⟩
  · intro d hd
    obtain ⟨C, hc, ht⟩ := h.gradient_lower ν hb hg hd
    refine ⟨C, hc, ?_⟩
    filter_upwards [ht, hS] with i hi hsi
    have hr := Weight.gradientRates_of_entropy (fun _ _ _ ↦ Set.mem_univ _) hi
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans
      ((hg.gradientGap_spec ν hsi (W i)).2 (fun f _ ↦ hr f (Set.mem_univ _)))
  · intro d hd
    obtain ⟨C, hc, ht⟩ := h.gradient_lower ν hb hg hd
    refine ⟨C, hc, ?_⟩
    filter_upwards [ht, hS, hs] with i hi hsi ha
    exact (Weight.gradientEntropyRate_spec ha (hg.gradientGap_spec ν hsi (W i))).1.2
      (fun f _ ↦ hi f (Set.mem_univ _))
  · intro d hd
    obtain ⟨C, hc, ht⟩ := h.gradient_upper ν hb hg hS hd
    refine ⟨C, hc, ?_⟩
    filter_upwards [ht, hS, hs] with i hi hsi ha
    have hle := (Weight.gradientEntropyRate_spec ha (hg.gradientGap_spec ν hsi (W i))).2.trans hi
    linarith only [hle, show 0 < (C * exp (β i * d))⁻¹ by positivity]

end Landscape

end LGT.HeatBath

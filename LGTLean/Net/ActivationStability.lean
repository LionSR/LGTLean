/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AngularDepth

/-!
# Stability of activation energies under subexponential perturbations

Let `E` be a finite set of variables with values in a compact space `G` with probability measures
`μ e`, and `A` a continuous function on `G^E`, the action. The heat-bath dynamics of a positive
continuous density `W` (`LGT.HeatBath.Weight`) resamples single variables. For the densities
`e^{-β A}` its rates vanish like `e^{-β D}`. Here `D` is the critical depth
`LGT.HeatBath.Landscape.depth A z` of a minimum `z` of `A`: the smallest `D` such that every
configuration `x` can be joined to `z` by changes of single variables without passing above
`A x + D + δ`, for any `δ > 0`.

This file replaces `e^{-β A}` by densities `W i`, `i → l`, that only agree with it on the
exponential scale: for every `ε > 0` there are, eventually, constants `c` with

`e^{β i (c - A)} ≤ W i ≤ e^{β i ε} e^{β i (c - A)}`

(`LGT.HeatBath.Landscape.Scales A β W l`), where `β i → ∞`. The exponential rates are the same. The
proof compares variances, entropies and gradient forms for two densities whose ratio is bounded on
both sides; each comparison costs the product of the two bounds.

## Main results

* `LGT.HeatBath.Landscape.Scales.tendsto_log_jump_rates`: `log (rate) / β → -depth A z` for the
  spectral gap and for the entropy rates of the heat-bath dynamics.
* `LGT.HeatBath.Landscape.Scales.tendsto_log_angular_rates`: for `G` the circle,
  `log (rate) / β → -D` for the best constants in the Poincaré and the log-Sobolev inequality with
  the gradient in the angles. The number `D` is given by the hypothesis
  `LGT.HeatBath.Landscape.GradientBounds ν A U D`: for every `d > D` the log-Sobolev inequality
  holds for `e^{β (c - A)}`, `β ≥ 0`, with the rate `(C e^{β d})⁻¹`, `C` independent of `β`; and for
  every `d < D` some `f ∈ U` has zero gradient where `A < b + d`, and two different values at points
  with `A < b`, for some `b`. It can differ from the depth above.
-/

noncomputable section

open Finset Real Filter Topology MeasureTheory

namespace LGT.HeatBath

variable {E G ι : Type*} [TopologicalSpace G] {l : Filter ι} {β : ι → ℝ}

namespace Landscape

/-- The densities `W i` are of the order `e^{-β i A}` on the exponential scale: for every `ε > 0`,
eventually along `l`, there is a constant `c` with
`e^{β i (c - A x)} ≤ W i x ≤ e^{β i ε} e^{β i (c - A x)}` for all `x`. The constant `c` may depend
on `i` and `ε`. -/
def Scales (A : C(E → G, ℝ)) (β : ι → ℝ) (W : ι → Weight E G) (l : Filter ι) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ∃ c : ℝ, ∀ x, exp (β i * (c - A x)) ≤ (W i).val x ∧
    (W i).val x ≤ exp (β i * ε) * exp (β i * (c - A x))

/-- The density `x ↦ e^{β (c - A x)}`. -/
def gibbs (A : C(E → G, ℝ)) (β c : ℝ) : Weight E G where
  val := ⟨fun x ↦ exp (β * (c - A x)), by fun_prop⟩
  pos _ := exp_pos _

variable {A : C(E → G, ℝ)} {W : ι → Weight E G}

/-- If `β → ∞` and `e^{β i (c - A)} ≤ W i ≤ C e^{β i (c - A)}` with a fixed `C` and constants `c`
that may depend on `i`, then `Scales A β W l`. -/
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

/-- If `β → ∞` and `W i = e^{β i (c - A)}` with constants `c` that may depend on `i`, then
`Scales A β W l`. -/
theorem Scales.of_law (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i)) : Scales A β W l := by
  apply Scales.of_bounded hb (C := 1)
  filter_upwards [hw] with i hi
  obtain ⟨c, hc⟩ := hi
  exact ⟨c, fun x ↦ by simp only [hc x, one_mul, le_refl, and_self]⟩

/-- For every `ε > 0`, eventually, `U ≤ W i ≤ e^{β i ε} U` for a density `U = e^{β i (c - A)}`. -/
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

/-- If `U` satisfies approximate tensorization of the entropy with the constant `K` and `W ≤ b U`,
`U ≤ c W`, then `W` satisfies it with the constant `b c K`. -/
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

/-- If every configuration can be joined to `z` with an excess of at most `D` over its own action,
and `D < d`, then, eventually, `W i` satisfies approximate tensorization with the constant
`C e^{β i d}`. -/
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

/-- Let `z` be a minimum of `A` and `d < depth A z`. Eventually, the spectral gap of the heat-bath
dynamics of `W i` is at most `(C e^{β i d})⁻¹`, for a constant `C > 0`. -/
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

/-- **The activation energy of the heat-bath dynamics is stable.** Let `z` be a minimum of `A`,
`β → ∞` and `Scales A β W l`. Then `log (gap) / β` and `log (entropy rate) / β` tend to
`-depth A z`, for the spectral gap in `L²` and the entropy rate with every parameter `θ ≥ 0`. -/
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

/-- If the Poincaré inequality with the angular gradient holds for `U` with the rate `ρ ≥ 0` and
`W ≤ b U`, `U ≤ c W`, then it holds for `W` with the rate `ρ / (b c)`. -/
theorem Weight.gradientRates_compare (h : ρ ∈ U.gradientRates ν S) (hρ : 0 ≤ ρ)
    (hb : 0 < b) (hc : 0 < c)
    (h₁ : ∀ x, W.val x ≤ b * U.val x) (h₂ : ∀ x, U.val x ≤ c * W.val x) :
    ρ / (b * c) ∈ W.gradientRates ν S := fun f hf J hJ ↦
  gradient_compare hρ hb hc h₂ (W.energy_le_mul _ h₁ univ f) (h f hf J hJ)

/-- If the log-Sobolev inequality with the angular gradient holds for `U` with the rate `ρ ≥ 0` and
`W ≤ b U`, `U ≤ c W`, then it holds for `W` with the rate `ρ / (b c)`. -/
theorem Weight.gradientEntropyRates_compare (h : ρ ∈ U.gradientEntropyRates ν S) (hρ : 0 ≤ ρ)
    (hb : 0 < b) (hc : 0 < c)
    (h₁ : ∀ x, W.val x ≤ b * U.val x) (h₂ : ∀ x, U.val x ≤ c * W.val x) :
    ρ / (b * c) ∈ W.gradientEntropyRates ν S := fun f hf J hJ ↦
  gradient_compare hρ hb hc h₂ (W.entropyOf_le_mul _ h₁ univ
    (show 0 ≤ f ^ 2 from fun x ↦ _root_.sq_nonneg (f x))) (h f hf J hJ)

/-- If `U = c W` with `c > 0`, then `U` and `W` have the same optimal rates in the Poincaré and the
log-Sobolev inequality with the angular gradient, for every class `S` of test functions. -/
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
/-- Under `GradientBounds ν A U D` and for `d > D`, eventually, the log-Sobolev inequality with the
angular gradient holds for `W i` with the rate `(C e^{β i d})⁻¹`, on all test functions. -/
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

/-- Under `GradientBounds ν A U D`, for `d < D` and classes `S i` of test functions that contain
`U`, eventually, the optimal rate in the Poincaré inequality with the angular gradient is at most
`(C e^{β i d})⁻¹`. -/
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

/-- **The activation energy of the gradient dynamics on circles is stable.** Assume
`GradientBounds ν A U D`, `β → ∞` and `Scales A β W l`, and let the classes `S i` of test functions
contain `U` and be closed under the addition of constants. Then `log (rate) / β → -D` for the
optimal rates in the Poincaré and the log-Sobolev inequality with the angular gradient on `S i`. -/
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

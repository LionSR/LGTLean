/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AverageGain
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Wave functions on two products of probability spaces

Let `m` and `m'` be probability measures on `Ω` and `Ω'`, and let `κ x`, `x ∈ Ω`, be probability
measures on `Ω'` with the mean `m'`. A function `F ≥ 0` on the product `Ω'^I` gives the function

`f(x) = (∫ F(x')² Π_i κ(x_i, dx'_i)) ^ (1/2)`

on `Ω^I`. It has the same norm (`LGT.lintegral_sq_condRoot`), and the mean product of the function
and of the function with a new value of the variable `i`,

`updateGain F = ∫ dx ∫ dt F(x) F(x with x_i = t)`,

does not decrease (`LGT.updateGain_le`). This is the inequality of Cauchy and Schwarz. So the
operators `1 - P_i`, `P_i` the average over one variable, and every constraint that holds on `Ω^I`
where it holds on `Ω'^I`, have at most the same mean in `f` as in `F`.
-/

open MeasureTheory Function Finset
open scoped ENNReal

noncomputable section

namespace LGT

variable {I Ω Ω' : Type*} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The integral of a product of functions of independent variables. -/
theorem lintegral_pi_prod {m : I → Measure Ω} [∀ i, IsProbabilityMeasure (m i)]
    {u : I → Ω → ℝ≥0∞} (hu : ∀ i, Measurable (u i)) :
    ∫⁻ x, ∏ i, u i (x i) ∂Measure.pi m = ∏ i, ∫⁻ x, u i x ∂m i := by
  have h1 := ProbabilityTheory.iIndepFun_pi (μ := m) (X := u) fun i ↦ (hu i).aemeasurable
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun univ _ h1
    fun i ↦ (hu i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ ↦ (measurePreserving_eval m i).lintegral_comp (hu i)

section Update

variable [DecidableEq I] {m : I → Measure Ω} [∀ i, IsProbabilityMeasure (m i)]

/-- A new value of one variable. -/
theorem map_update_pi (i : I) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (I → Ω) × Ω ↦ update p.1 i p.2) ((Measure.pi m).prod ν)
      (Measure.pi (update m i ν)) := by
  have h0 : Measurable fun p : (I → Ω) × Ω ↦ update p.1 i p.2 := measurable_update'
  have : ∀ j, IsProbabilityMeasure (update m i ν j) := fun j ↦ by
    by_cases h : j = i
    · subst h; simpa
    · simpa [h] using inferInstanceAs (IsProbabilityMeasure (m j))
  refine ⟨h0, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply h0 (MeasurableSet.univ_pi hs)]
  have h1 : (fun p : (I → Ω) × Ω ↦ update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h, h'⟩ j
      by_cases hj : j = i
      · subst hj; simpa
      · simpa [hj] using h j
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun j ↦ update m i ν j (s j)) (mem_univ i)]
  simp only [update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun j hj ↦ ?_
  rw [update_of_ne (ne_of_mem_erase hj), update_of_ne (ne_of_mem_erase hj)]

end Update

variable (m : Measure Ω) (m' : Measure Ω') [IsProbabilityMeasure m] [IsProbabilityMeasure m']

/-- **The mean product of a function and of the function with a new value of a variable.** -/
def updateGain [DecidableEq I] (i : I) (F : (I → Ω) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ t, F x * F (update x i t) ∂m ∂Measure.pi fun _ : I ↦ m

omit [IsProbabilityMeasure m'] in
variable {m} in
/-- The mean product is at most the square norm. -/
theorem updateGain_le_lintegral_sq [DecidableEq I] {F : (I → Ω) → ℝ≥0∞} (hF : Measurable F)
    (i : I) : updateGain m i F ≤ ∫⁻ x, F x ^ 2 ∂Measure.pi fun _ ↦ m := by
  have h1 := map_update_pi (m := fun _ : I ↦ m) i m
  have h2 : update (fun _ : I ↦ m) i m = fun _ ↦ m := update_eq_self i _
  rw [h2] at h1
  have h3 := measurePreserving_fst (μ := Measure.pi fun _ : I ↦ m) (ν := m)
  rw [updateGain, ← lintegral_prod (fun p : (I → Ω) × Ω ↦ F p.1 * F (update p.1 i p.2))
    ((hF.comp measurable_fst).mul (hF.comp h1.measurable)).aemeasurable]
  refine (lintegral_mul_le_sqrt (hF.comp measurable_fst).aemeasurable
    (hF.comp h1.measurable).aemeasurable).trans (le_of_eq ?_)
  have h4 := h3.lintegral_comp (hF.pow_const 2)
  have h5 := h1.lintegral_comp (hF.pow_const 2)
  refine (congrArg₂ (fun a b ↦ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) h4 h5).trans ?_
  rw [← sq, sq_sqrt]

variable {m m'} {κ : Ω → Measure Ω'} [∀ x, IsProbabilityMeasure (κ x)]

variable (κ) in
/-- The product of the measures `κ (x i)`. -/
def piKernel (x : I → Ω) : Measure (I → Ω') := Measure.pi fun i ↦ κ (x i)

instance (x : I → Ω) : IsProbabilityMeasure (piKernel κ x) := by
  unfold piKernel; infer_instance

theorem measurable_piKernel (hκ : Measurable κ) : Measurable (piKernel (I := I) κ) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_pi (α := fun _ : I ↦ Ω')).symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp only [piKernel, Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ ↦
    (Measure.measurable_coe (hs i (Set.mem_univ i))).comp (hκ.comp (measurable_pi_apply i))

theorem bind_piKernel (hκ : Measurable κ) (hm : m.bind κ = m') :
    (Measure.pi fun _ : I ↦ m).bind (piKernel κ) = Measure.pi fun _ ↦ m' := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (measurable_piKernel hκ).aemeasurable]
  simp only [piKernel, Measure.pi_pi]
  rw [lintegral_pi_prod (u := fun i x ↦ κ x (s i)) fun i ↦ (Measure.measurable_coe (hs i)).comp hκ]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← hm, Measure.bind_apply (hs i) hκ.aemeasurable]

/-- **The root of the mean square** of a function. -/
def condRoot (κ : Ω → Measure Ω') (F : (I → Ω') → ℝ≥0∞) (x : I → Ω) : ℝ≥0∞ :=
  (∫⁻ x', F x' ^ 2 ∂piKernel κ x) ^ (1 / 2 : ℝ)

variable {F : (I → Ω') → ℝ≥0∞}

theorem lintegral_piKernel (hκ : Measurable κ) (hm : m.bind κ = m') {u : (I → Ω') → ℝ≥0∞}
    (hu : Measurable u) : ∫⁻ x, ∫⁻ x', u x' ∂piKernel κ x ∂(Measure.pi fun _ ↦ m) =
      ∫⁻ x', u x' ∂Measure.pi fun _ ↦ m' := by
  rw [← bind_piKernel hκ hm, Measure.lintegral_bind (measurable_piKernel hκ).aemeasurable
    hu.aemeasurable]

theorem measurable_condRoot (hκ : Measurable κ) (hF : Measurable F) : Measurable (condRoot κ F) :=
  ((Measure.measurable_lintegral (hF.pow_const 2)).comp (measurable_piKernel hκ)).pow_const _

omit [MeasurableSpace Ω] [∀ (x : Ω), IsProbabilityMeasure (κ x)] in
theorem sq_condRoot (x : I → Ω) : condRoot κ F x ^ 2 = ∫⁻ x', F x' ^ 2 ∂piKernel κ x := sq_sqrt _

/-- The norm does not change. -/
theorem lintegral_sq_condRoot (hκ : Measurable κ) (hm : m.bind κ = m') (hF : Measurable F) :
    ∫⁻ x, condRoot κ F x ^ 2 ∂(Measure.pi fun _ ↦ m) = ∫⁻ x', F x' ^ 2 ∂Measure.pi fun _ ↦ m' := by
  simp only [sq_condRoot]
  exact lintegral_piKernel hκ hm (hF.pow_const 2)

/-- **The mean product with a new value of a variable** does not decrease. -/
theorem updateGain_le [DecidableEq I] (hκ : Measurable κ) (hm : m.bind κ = m') (hF : Measurable F)
    (i : I) : updateGain m' i F ≤ updateGain m i (condRoot κ F) := by
  have hup : Measurable fun p : (I → Ω') × Ω' ↦ update p.1 i p.2 := measurable_update'
  have hH : Measurable fun p : (I → Ω') × Ω' ↦ F p.1 * F (update p.1 i p.2) :=
    (hF.comp measurable_fst).mul (hF.comp hup)
  have h1 : updateGain m' i F = ∫⁻ x, ∫⁻ t, ∫⁻ x', ∫⁻ t', F x' * F (update x' i t') ∂κ t
      ∂piKernel κ x ∂m ∂(Measure.pi fun _ ↦ m) := by
    rw [updateGain, ← lintegral_piKernel hκ hm hH.lintegral_prod_right']
    refine lintegral_congr fun x ↦ ?_
    have h2 : ∀ x', ∫⁻ t', F x' * F (update x' i t') ∂m' =
        ∫⁻ t, ∫⁻ t', F x' * F (update x' i t') ∂κ t ∂m := fun x' ↦ by
      have h3 : Measurable fun t' ↦ F x' * F (update x' i t') :=
        hH.comp (measurable_prodMk_left (x := x'))
      rw [← hm, Measure.lintegral_bind hκ.aemeasurable h3.aemeasurable]
    simp only [h2]
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    have h3 : Measurable fun q : (I → Ω') × Ω ↦ κ q.2 := hκ.comp measurable_snd
    have h4 : ProbabilityTheory.IsMarkovKernel
      (⟨_, h3⟩ : ProbabilityTheory.Kernel ((I → Ω') × Ω) Ω') := ⟨fun q ↦
        inferInstanceAs (IsProbabilityMeasure (κ q.2))⟩
    exact Measurable.lintegral_kernel_prod_right (κ := ⟨_, h3⟩)
      (f := fun (q : (I → Ω') × Ω) t' ↦ F q.1 * F (update q.1 i t'))
      (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  rw [h1, updateGain]
  refine lintegral_mono fun x ↦ lintegral_mono fun t ↦ ?_
  have h2 : ∫⁻ x', ∫⁻ t', F x' * F (update x' i t') ∂κ t ∂piKernel κ x =
      ∫⁻ p, F p.1 * F (update p.1 i p.2) ∂(piKernel κ x).prod (κ t) :=
    (lintegral_prod _ hH.aemeasurable).symm
  rw [h2]
  refine (lintegral_mul_le_sqrt (hF.comp measurable_fst).aemeasurable
    (hF.comp hup).aemeasurable).trans (le_of_eq ?_)
  have h3 := measurePreserving_fst (μ := piKernel κ x) (ν := κ t)
  have h4 := map_update_pi (m := fun j ↦ κ (x j)) i (κ t)
  have h5 : update (fun j ↦ κ (x j)) i (κ t) = fun j ↦ κ (update x i t j) :=
    (comp_update κ x i t).symm
  rw [h5] at h4
  have h6 := h3.lintegral_comp (hF.pow_const 2)
  have h7 := h4.lintegral_comp (hF.pow_const 2)
  exact congrArg₂ (fun a b ↦ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) h6 h7

/-- **Constraints.** If `S'` holds only for points over `S`, its mean does not decrease. -/
theorem setLIntegral_sq_le (hκ : Measurable κ) (hm : m.bind κ = m') (hF : Measurable F)
    {S : Set (I → Ω)} {S' : Set (I → Ω')} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (h : ∀ x, x ∉ S → ∀ᵐ x' ∂piKernel κ x, x' ∉ S') :
    ∫⁻ x' in S', F x' ^ 2 ∂(Measure.pi fun _ ↦ m') ≤
      ∫⁻ x in S, condRoot κ F x ^ 2 ∂Measure.pi fun _ ↦ m := by
  rw [← lintegral_indicator hS', ← lintegral_indicator hS,
    ← lintegral_piKernel hκ hm ((hF.pow_const 2).indicator hS')]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, sq_condRoot]
    exact lintegral_mono fun x' ↦ Set.indicator_le_self' (fun _ _ ↦ bot_le) _
  · rw [Set.indicator_of_notMem hx, lintegral_congr_ae ((h x hx).mono fun x' hx' ↦
      Set.indicator_of_notMem hx' _), lintegral_zero]

end LGT

end

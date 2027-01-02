/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelCoupling
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# New values with a density

Let `m` be a probability measure on `Ω` and `w(x, y) ≥ 0` a symmetric function with
`∫ w(x, y) dy = 1` (`LGT.IsDensity`). A new value `t` of a variable is chosen with the density
`w(x_i, t)`, which depends on the old value. The mean product of a function of finitely many
variables with the function with a new value of the variable `i` is

`densityGain F = ∫ dx ∫ dt F(x) F(x with x_i = t) w(x_i, t)`.

For `w = 1` this is `LGT.updateGain`.

Let `κ x`, `x ∈ Ω`, be probability measures on `Ω'` with the mean `m'`. A density `w` on `Ω'` gives
the density `∫ ∫ w(x', y') κ(x, dx') κ(y, dy')` on `Ω` (`LGT.liftDensity`).

* `LGT.IsDensity.lift`: this is a density, with the same upper bound.
* `LGT.densityGain_lift_le`: **if `κ'` are the conditional laws in the other direction, the gain of
  a function `f` on `Ω^I` is at most that of `(∫ f² dκ') ^ (1/2)` on `Ω'^I`.**
-/

open MeasureTheory Function Finset
open scoped ENNReal

noncomputable section

namespace LGT

variable {I Ω Ω' : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **A symmetric density** for the new value, given the old one. -/
structure IsDensity (m : Measure Ω) (w : Ω → Ω → ℝ≥0∞) : Prop where
  measurable : Measurable (uncurry w)
  symm : ∀ x y, w x y = w y x
  lintegral : ∀ x, ∫⁻ y, w x y ∂m = 1

/-- **The mean product of a function and of the function with a new value of a variable**, which has
the density `w`. -/
def densityGain (m : Measure Ω) (w : Ω → Ω → ℝ≥0∞) (i : I) (F : (I → Ω) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ t, F x * F (update x i t) * w (x i) t ∂m ∂Measure.pi fun _ : I ↦ m

/-- The uniform choice of the new value. -/
theorem densityGain_one (m : Measure Ω) (i : I) (F : (I → Ω) → ℝ≥0∞) :
    densityGain m (fun _ _ ↦ 1) i F = updateGain m i F := by
  simp only [densityGain, updateGain, mul_one]

theorem isDensity_one (m : Measure Ω) [IsProbabilityMeasure m] : IsDensity m fun _ _ ↦ 1 :=
  ⟨measurable_const, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- The density between the laws of two values. -/
def liftDensity (κ : Ω → Measure Ω') (w : Ω' → Ω' → ℝ≥0∞) (x y : Ω) : ℝ≥0∞ :=
  ∫⁻ x', ∫⁻ y', w x' y' ∂κ y ∂κ x

section Lift

variable {m : Measure Ω} {m' : Measure Ω'} [IsProbabilityMeasure m] [IsProbabilityMeasure m']
  {κ : Ω → Measure Ω'} [∀ x, IsProbabilityMeasure (κ x)] {w : Ω' → Ω' → ℝ≥0∞}

/-- **The lifted density is a density.** -/
theorem IsDensity.lift (hw : IsDensity m' w) (hκ : Measurable κ) (hm : m.bind κ = m') :
    IsDensity m (liftDensity κ w) where
  measurable := by
    have h1 : Measurable fun p : Ω × Ω ↦ (κ p.1).prod (κ p.2) := by
      refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prod.symm
        isPiSystem_prod ?_
      rintro _ ⟨s, hs, t, ht, rfl⟩
      simp only [Measure.prod_prod]
      exact ((Measure.measurable_coe hs).comp (hκ.comp measurable_fst)).mul
        ((Measure.measurable_coe ht).comp (hκ.comp measurable_snd))
    have h2 : uncurry (liftDensity κ w) =
        fun p ↦ ∫⁻ q, uncurry w q ∂(κ p.1).prod (κ p.2) := by
      funext ⟨x, y⟩
      rw [lintegral_prod _ hw.measurable.aemeasurable]
      rfl
    rw [h2]
    exact (Measure.measurable_lintegral hw.measurable).comp h1
  symm x y := by
    rw [liftDensity, liftDensity, lintegral_lintegral_swap hw.measurable.aemeasurable]
    simp only [hw.symm]
  lintegral x := by
    have h1 : ∀ y, liftDensity κ w x y = ∫⁻ y', ∫⁻ x', w x' y' ∂κ x ∂κ y := fun y ↦
      lintegral_lintegral_swap hw.measurable.aemeasurable
    have h3 : Measurable (uncurry fun y' x' ↦ w x' y') := hw.measurable.comp measurable_swap
    simp only [h1]
    have h4 : Measurable fun y' ↦ ∫⁻ x', w x' y' ∂κ x := h3.lintegral_prod_right'
    rw [← Measure.lintegral_bind hκ.aemeasurable (f := fun y' ↦ ∫⁻ x', w x' y' ∂κ x)
      h4.aemeasurable, hm, lintegral_lintegral_swap h3.aemeasurable]
    simp [hw.lintegral]

omit [IsProbabilityMeasure m] [IsProbabilityMeasure m'] in
/-- The same upper bound. -/
theorem liftDensity_le {C : ℝ≥0∞} (hC : ∀ x y, w x y ≤ C) (x y : Ω) : liftDensity κ w x y ≤ C :=
  calc _ ≤ ∫⁻ _, ∫⁻ _, C ∂κ y ∂κ x := lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ hC _ _
    _ = C := by simp

/-! ### Two variables -/

/-- The integral of a measurable function for a measurable family of probability measures. -/
theorem measurable_lintegral_family {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    {μ : Z → Measure A} [∀ z, IsProbabilityMeasure (μ z)] (hμ : Measurable μ)
    {H : Z × A → ℝ≥0∞} (hH : Measurable H) : Measurable fun z ↦ ∫⁻ a, H (z, a) ∂μ z := by
  let K : ProbabilityTheory.Kernel Z A := ⟨μ, hμ⟩
  have : ProbabilityTheory.IsMarkovKernel K :=
    ⟨fun z ↦ inferInstanceAs (IsProbabilityMeasure (μ z))⟩
  exact Measurable.lintegral_kernel_prod_right' (κ := K) hH

/-- The product of two measurable families of probability measures. -/
theorem measurable_prod_kernel {Z A B : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    [MeasurableSpace B] {μ : Z → Measure A} {ν : Z → Measure B} [∀ z, IsProbabilityMeasure (μ z)]
    [∀ z, IsProbabilityMeasure (ν z)] (hμ : Measurable μ) (hν : Measurable ν) :
    Measurable fun z ↦ (μ z).prod (ν z) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prod.symm
    isPiSystem_prod ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩
  simp only [Measure.prod_prod]
  exact ((Measure.measurable_coe hs).comp hμ).mul ((Measure.measurable_coe ht).comp hν)

/-- A function of a point and a new value, from the conditional laws. -/
theorem lintegral_pi_lintegral (hκ : Measurable κ) (hm : m.bind κ = m')
    {H : (I → Ω') × Ω' → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ U, ∫⁻ t', H (U, t') ∂m' ∂(Measure.pi fun _ : I ↦ m') =
      ∫⁻ x, ∫⁻ t, ∫⁻ U, ∫⁻ t', H (U, t') ∂κ t ∂piKernel κ x ∂m ∂(Measure.pi fun _ : I ↦ m) := by
  rw [← lintegral_piKernel hκ hm hH.lintegral_prod_right']
  refine lintegral_congr fun x ↦ ?_
  have h2 : ∀ U, ∫⁻ t', H (U, t') ∂m' = ∫⁻ t, ∫⁻ t', H (U, t') ∂κ t ∂m := fun U ↦ by
    rw [← hm, Measure.lintegral_bind hκ.aemeasurable (f := fun t' ↦ H (U, t'))
      (hH.comp measurable_prodMk_left).aemeasurable]
  simp only [h2]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  have h3 : Measurable fun q : (I → Ω') × Ω ↦ (Measure.dirac q.1).prod (κ q.2) :=
    measurable_prod_kernel (Measure.measurable_dirac.comp measurable_fst) (hκ.comp measurable_snd)
  have h4 : (uncurry fun (U : I → Ω') (t : Ω) ↦ ∫⁻ t', H (U, t') ∂κ t) =
      fun q : (I → Ω') × Ω ↦ ∫⁻ p, H p ∂(Measure.dirac q.1).prod (κ q.2) := by
    funext q
    rw [lintegral_prod _ hH.aemeasurable, lintegral_dirac' _ hH.lintegral_prod_right']
    rfl
  rw [h4]
  exact (Measure.measurable_lintegral hH).comp h3

/-- **The gain for a lifted density**, from the pairs of values. -/
theorem densityGain_lift_eq (hw : Measurable (uncurry w)) (i : I) (f : (I → Ω) → ℝ≥0∞) :
    densityGain m (liftDensity κ w) i f = ∫⁻ x, ∫⁻ t, ∫⁻ U, ∫⁻ t', f x * f (update x i t) *
      w (U i) t' ∂κ t ∂piKernel κ x ∂m ∂(Measure.pi fun _ : I ↦ m) := by
  refine lintegral_congr fun x ↦ lintegral_congr fun t ↦ ?_
  have h1 : ∀ U : I → Ω', ∫⁻ t', f x * f (update x i t) * w (U i) t' ∂κ t =
      f x * f (update x i t) * ∫⁻ t', w (U i) t' ∂κ t := fun U ↦
    lintegral_const_mul _ (hw.comp measurable_prodMk_left)
  simp only [h1]
  have h2 : Measurable fun x' ↦ ∫⁻ t', w x' t' ∂κ t := hw.lintegral_prod_right'
  rw [lintegral_const_mul (f := fun U : I → Ω' ↦ ∫⁻ t', w (U i) t' ∂κ t) _
    (h2.comp (measurable_pi_apply i)), liftDensity]
  congr 1
  exact ((measurePreserving_eval (fun i ↦ κ (x i)) i).lintegral_comp h2).symm

/-- **The conditional laws in both directions.** -/
structure IsCoupled (m : Measure Ω) (m' : Measure Ω') (κ : Ω → Measure Ω') (κ' : Ω' → Measure Ω) :
    Prop where
  measurable : Measurable κ
  measurable' : Measurable κ'
  swap : ∀ s s', MeasurableSet s → MeasurableSet s' →
    ∫⁻ x in s, κ x s' ∂m = ∫⁻ x' in s', κ' x' s ∂m'

variable {κ' : Ω' → Measure Ω} [∀ x', IsProbabilityMeasure (κ' x')]

theorem IsCoupled.symm (h : IsCoupled m m' κ κ') : IsCoupled m' m κ' κ :=
  ⟨h.measurable', h.measurable, fun s s' hs hs' ↦ (h.swap s' s hs' hs).symm⟩

theorem IsCoupled.bind (h : IsCoupled m m' κ κ') : m.bind κ = m' := by
  refine Measure.ext fun s hs ↦ ?_
  have h1 := h.swap Set.univ s MeasurableSet.univ hs
  rw [Measure.restrict_univ] at h1
  rw [Measure.bind_apply hs h.measurable.aemeasurable, h1]
  simp

/-- The joint law does not depend on the direction. -/
theorem IsCoupled.lintegral_swap (h : IsCoupled m m' κ κ') {H : Ω × Ω' → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ x, ∫⁻ x', H (x, x') ∂κ x ∂m = ∫⁻ x', ∫⁻ x, H (x, x') ∂κ' x' ∂m' := by
  set J : Measure (Ω × Ω') := m.bind fun x ↦ (Measure.dirac x).prod (κ x) with hJ
  set J' : Measure (Ω × Ω') := m'.bind fun x' ↦ (κ' x').prod (Measure.dirac x') with hJ'
  have h1 : Measurable fun x ↦ (Measure.dirac x).prod (κ x) :=
    measurable_prod_kernel Measure.measurable_dirac h.measurable
  have h2 : Measurable fun x' ↦ (κ' x').prod (Measure.dirac x') :=
    measurable_prod_kernel h.measurable' Measure.measurable_dirac
  have hp : IsProbabilityMeasure J := ⟨by
    rw [hJ, Measure.bind_apply MeasurableSet.univ h1.aemeasurable]; simp⟩
  have h3 : J = J' := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨s, hs, s', hs', rfl⟩
      have hs1 : MeasurableSet s := hs
      have hs2 : MeasurableSet s' := hs'
      rw [hJ, hJ', Measure.bind_apply (hs1.prod hs2) h1.aemeasurable,
        Measure.bind_apply (hs1.prod hs2) h2.aemeasurable]
      simp only [Measure.prod_prod, Measure.dirac_apply' _ hs1, Measure.dirac_apply' _ hs2]
      have h4 := h.swap s s' hs1 hs2
      rw [← lintegral_indicator hs1, ← lintegral_indicator hs2] at h4
      refine Eq.trans (lintegral_congr fun x ↦ ?_) (h4.trans (lintegral_congr fun x' ↦ ?_))
      · by_cases hx : x ∈ s <;> simp [hx]
      · by_cases hx : x' ∈ s' <;> simp [hx]
    · rw [measure_univ, hJ', Measure.bind_apply MeasurableSet.univ h2.aemeasurable]
      simp
  have h4 : ∫⁻ q, H q ∂J = ∫⁻ x, ∫⁻ x', H (x, x') ∂κ x ∂m := by
    rw [hJ, Measure.lintegral_bind h1.aemeasurable hH.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_prod _ hH.aemeasurable, lintegral_dirac' _ hH.lintegral_prod_right']
  have h5 : ∫⁻ q, H q ∂J' = ∫⁻ x', ∫⁻ x, H (x, x') ∂κ' x' ∂m' := by
    rw [hJ', Measure.lintegral_bind h2.aemeasurable hH.aemeasurable]
    refine lintegral_congr fun x' ↦ ?_
    have h6 : Measurable fun y ↦ ∫⁻ x, H (x, y) ∂κ' x' :=
      (hH.comp measurable_swap).lintegral_prod_right'
    rw [lintegral_prod_symm _ hH.aemeasurable, lintegral_dirac' _ h6]
  rw [← h4, ← h5, h3]

omit [DecidableEq I] in
private theorem setLIntegral_box (h : IsCoupled m m' κ κ') {s : I → Set Ω} {s' : I → Set Ω'}
    (hs : ∀ i, MeasurableSet (s i)) (hs' : ∀ i, MeasurableSet (s' i)) :
    ∫⁻ x in Set.univ.pi s, piKernel κ x (Set.univ.pi s') ∂(Measure.pi fun _ : I ↦ m) =
      ∏ i, ∫⁻ x in s i, κ x (s' i) ∂m := by
  classical
  have h1 : ∀ i, Measurable ((s i).indicator fun x ↦ κ x (s' i)) := fun i ↦
    ((Measure.measurable_coe (hs' i)).comp h.measurable).indicator (hs i)
  simp only [← lintegral_indicator (hs _)]
  rw [← lintegral_pi_prod h1, ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx, piKernel, Measure.pi_pi]
    exact prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) (fun x ↦ κ x (s' i))).symm
  · rw [Set.indicator_of_notMem hx]
    rw [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm

omit [DecidableEq I] [IsProbabilityMeasure m'] in
/-- Two families of measures that agree on boxes. -/
private theorem swap_of_boxes [IsProbabilityMeasure m'] (hκ : Measurable κ)
    {s : Set (I → Ω)} (h : ∀ s' : I → Set Ω', (∀ i, MeasurableSet (s' i)) →
      ∫⁻ x in s, piKernel κ x (Set.univ.pi s') ∂(Measure.pi fun _ : I ↦ m) =
        ∫⁻ x' in Set.univ.pi s', piKernel κ' x' s ∂(Measure.pi fun _ : I ↦ m'))
    {s' : Set (I → Ω')} (hs' : MeasurableSet s') :
    ∫⁻ x in s, piKernel κ x s' ∂(Measure.pi fun _ : I ↦ m) =
      ∫⁻ x' in s', piKernel κ' x' s ∂(Measure.pi fun _ : I ↦ m') := by
  have hp := measurable_piKernel (I := I) hκ
  set A : Measure (I → Ω') := ((Measure.pi fun _ : I ↦ m).restrict s).bind (piKernel κ) with hA
  set B : Measure (I → Ω') := (Measure.pi fun _ : I ↦ m').withDensity fun x' ↦ piKernel κ' x' s
    with hB
  have hA1 : ∀ t, MeasurableSet t → A t = ∫⁻ x in s, piKernel κ x t ∂(Measure.pi fun _ : I ↦ m) :=
    fun t ht ↦ Measure.bind_apply ht hp.aemeasurable
  have hB1 : ∀ t, MeasurableSet t → B t =
      ∫⁻ x' in t, piKernel κ' x' s ∂(Measure.pi fun _ : I ↦ m') := fun t ht ↦
    withDensity_apply _ ht
  have hfin : IsFiniteMeasure A := ⟨by
    rw [hA1 _ MeasurableSet.univ]
    simp only [measure_univ, lintegral_const, one_mul]
    exact measure_lt_top _ _⟩
  have h1 : A = B := by
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : ∀ i, MeasurableSet (t i) := fun i ↦ ht i trivial
      rw [hA1 _ (MeasurableSet.univ_pi ht'), hB1 _ (MeasurableSet.univ_pi ht'), h t ht']
    · have h2 := h (fun _ ↦ Set.univ) fun _ ↦ MeasurableSet.univ
      rw [Set.pi_univ] at h2
      rw [hA1 _ MeasurableSet.univ, hB1 _ MeasurableSet.univ, h2]
  rw [← hA1 _ hs', ← hB1 _ hs', h1]

omit [DecidableEq I] in
/-- The conditional laws of finitely many variables. -/
theorem IsCoupled.pi (h : IsCoupled m m' κ κ') : IsCoupled (Measure.pi fun _ : I ↦ m)
    (Measure.pi fun _ : I ↦ m') (piKernel κ) (piKernel κ') where
  measurable := measurable_piKernel h.measurable
  measurable' := measurable_piKernel h.measurable'
  swap s s' hs hs' := by
    refine swap_of_boxes h.measurable (fun t' ht' ↦ ?_) hs'
    refine (swap_of_boxes h.measurable'
      (fun t ht ↦ ?_) hs).symm
    rw [setLIntegral_box h.symm ht' ht, setLIntegral_box h ht ht']
    exact prod_congr rfl fun i _ ↦ (h.swap _ _ (ht i) (ht' i)).symm

/-- **The gain of a function does not decrease** in the other direction. -/
theorem densityGain_lift_le (h : IsCoupled m m' κ κ') (hw : Measurable (uncurry w)) (i : I)
    {f : (I → Ω) → ℝ≥0∞} (hf : Measurable f) :
    densityGain m (liftDensity κ w) i f ≤ densityGain m' w i (condRoot κ' f) := by
  have hup : Measurable fun p : (I → Ω) × Ω ↦ update p.1 i p.2 := measurable_update'
  have hup' : Measurable fun p : (I → Ω') × Ω' ↦ update p.1 i p.2 := measurable_update'
  -- the function of the four variables `((x, U), t', t)`
  let H : (((I → Ω) × (I → Ω')) × Ω') × Ω → ℝ≥0∞ := fun q ↦
    f q.1.1.1 * f (update q.1.1.1 i q.2) * w (q.1.1.2 i) q.1.2
  have hx : Measurable fun q : (((I → Ω) × (I → Ω')) × Ω') × Ω ↦ q.1.1.1 := by fun_prop
  have hU : Measurable fun q : (((I → Ω) × (I → Ω')) × Ω') × Ω ↦ q.1.1.2 i := by fun_prop
  have ht' : Measurable fun q : (((I → Ω) × (I → Ω')) × Ω') × Ω ↦ q.1.2 := by fun_prop
  have hH : Measurable H := ((hf.comp hx).mul (hf.comp (hup.comp (hx.prodMk measurable_snd)))).mul
    (hw.comp (hU.prodMk ht'))
  have hH1 : Measurable fun q : ((I → Ω) × (I → Ω')) × Ω' ↦ ∫⁻ t, H (q, t) ∂κ' q.2 :=
    measurable_lintegral_family (μ := fun q : ((I → Ω) × (I → Ω')) × Ω' ↦ κ' q.2)
      (h.measurable'.comp measurable_snd) hH
  have hH2 : Measurable fun q : (I → Ω) × (I → Ω') ↦ ∫⁻ t', ∫⁻ t, H ((q, t'), t) ∂κ' t' ∂m' :=
    hH1.lintegral_prod_right'
  have h1 : ∀ x : I → Ω, ∫⁻ t, ∫⁻ U, ∫⁻ t', f x * f (update x i t) * w (U i) t' ∂κ t
      ∂piKernel κ x ∂m = ∫⁻ U, ∫⁻ t', ∫⁻ t, H (((x, U), t'), t) ∂κ' t' ∂m' ∂piKernel κ x :=
    fun x ↦ by
      have h2 : Measurable fun q : (Ω × (I → Ω')) × Ω' ↦ H (((x, q.1.2), q.2), q.1.1) :=
        hH.comp (by fun_prop)
      have h3 : Measurable (uncurry fun (t : Ω) (U : I → Ω') ↦
          ∫⁻ t', f x * f (update x i t) * w (U i) t' ∂κ t) :=
        measurable_lintegral_family (μ := fun q : Ω × (I → Ω') ↦ κ q.1)
          (h.measurable.comp measurable_fst) h2
      rw [lintegral_lintegral_swap h3.aemeasurable]
      refine lintegral_congr fun U ↦ ?_
      exact h.lintegral_swap (H := fun q ↦ H (((x, U), q.2), q.1)) (hH.comp (by fun_prop))
  rw [densityGain_lift_eq hw]
  simp only [h1]
  rw [h.pi.lintegral_swap (H := fun q ↦ ∫⁻ t', ∫⁻ t, H ((q, t'), t) ∂κ' t' ∂m') hH2]
  refine lintegral_mono fun U ↦ ?_
  have h4 : Measurable (uncurry fun (x : I → Ω) (t' : Ω') ↦
      ∫⁻ t, H (((x, U), t'), t) ∂κ' t') :=
    hH1.comp (by fun_prop : Measurable fun q : (I → Ω) × Ω' ↦ ((q.1, U), q.2))
  rw [lintegral_lintegral_swap h4.aemeasurable]
  refine lintegral_mono fun t' ↦ ?_
  have hff : Measurable fun p : (I → Ω) × Ω ↦ f p.1 * f (update p.1 i p.2) :=
    (hf.comp measurable_fst).mul (hf.comp hup)
  have h5 : ∫⁻ x, ∫⁻ t, H (((x, U), t'), t) ∂κ' t' ∂piKernel κ' U =
      (∫⁻ p, f p.1 * f (update p.1 i p.2) ∂(piKernel κ' U).prod (κ' t')) * w (U i) t' := by
    rw [lintegral_prod _ hff.aemeasurable, ← lintegral_mul_const _ hff.lintegral_prod_right']
    refine lintegral_congr fun x ↦ ?_
    have h6 : Measurable fun t ↦ f x * f (update x i t) :=
      hff.comp (measurable_prodMk_left (x := x))
    change ∫⁻ t, f x * f (update x i t) * w (U i) t' ∂κ' t' = _
    rw [lintegral_mul_const _ h6]
  rw [h5]
  refine mul_le_mul_left ?_ _
  refine (lintegral_mul_le_sqrt (hf.comp measurable_fst).aemeasurable
    (hf.comp hup).aemeasurable).trans (le_of_eq ?_)
  have h6 := (measurePreserving_fst (μ := piKernel κ' U) (ν := κ' t')).lintegral_comp
    (hf.pow_const 2)
  have h7 := map_update_pi (m := fun j ↦ κ' (U j)) i (κ' t')
  rw [show update (fun j ↦ κ' (U j)) i (κ' t') = fun j ↦ κ' (update U i t' j) from
    (comp_update κ' U i t').symm] at h7
  have h8 := h7.lintegral_comp (hf.pow_const 2)
  rw [condRoot, condRoot]
  congr 2

end Lift

end LGT

end

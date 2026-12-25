/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.TorusForms

/-!
# Smooth interpolation of functions on the grid

A function `f` on `ℤ_N^L` gives a `C¹` function on the torus, the average of `f (cell (y + σ))` over
small random shifts `σ`. The law of the shift can be chosen such that the derivative in the
direction `l` is an average of the difference quotients of `f` over small random shifts
(`LGT.Digitization.exists_interpolation`): the shift is the sum of a uniform element of
`[0, 1/N]^L` and an element with a continuous density. So interpolation does not raise the electric
energy.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Digitization

variable {L : Type*} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N]

/-! ### The uniform law on `[0, δ]` -/

/-- The uniform law on the image of `[0, δ]` in the circle. -/
def stepLaw (δ : ℝ) : Measure UnitAddCircle :=
  ENNReal.ofReal δ⁻¹ • (volume.restrict (Ioc 0 δ)).map ((↑) : ℝ → UnitAddCircle)

theorem measurable_coe_circle : Measurable ((↑) : ℝ → UnitAddCircle) :=
  (AddCircle.continuous_mk' 1).measurable

theorem isProbabilityMeasure_stepLaw {δ : ℝ} (hδ : 0 < δ) : IsProbabilityMeasure (stepLaw δ) := by
  constructor
  rw [stepLaw, smul_apply, Measure.map_apply measurable_coe_circle MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_pos.2 hδ).le, inv_mul_cancel₀ hδ.ne', ENNReal.ofReal_one]

theorem ae_stepLaw (δ : ℝ) :
    ∀ᵐ t ∂(stepLaw δ), ∃ r : ℝ, 0 ≤ r ∧ r ≤ δ ∧ t = (r : UnitAddCircle) := by
  have h1 : ∀ᵐ r ∂(volume.restrict (Ioc 0 δ)), r ∈ Ioc 0 δ := ae_restrict_mem measurableSet_Ioc
  have hK : IsClosed (((↑) : ℝ → UnitAddCircle) '' Icc 0 δ) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have h2 : ∀ᵐ t ∂((volume.restrict (Ioc 0 δ)).map ((↑) : ℝ → UnitAddCircle)),
      t ∈ ((↑) : ℝ → UnitAddCircle) '' Icc 0 δ :=
    (ae_map_iff (p := fun t ↦ t ∈ ((↑) : ℝ → UnitAddCircle) '' Icc 0 δ)
      measurable_coe_circle.aemeasurable hK.measurableSet).2 (by
        filter_upwards [h1] with r hr using ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩)
  have h3 := Measure.ae_smul_measure h2 (ENNReal.ofReal δ⁻¹)
  filter_upwards [h3] with t ⟨r, hr, ht⟩ using ⟨r, hr.1, hr.2, ht.symm⟩

theorem integral_stepLaw {δ : ℝ} (hδ : 0 < δ) {G : UnitAddCircle → ℝ} (hG : Continuous G) :
    ∫ t, G t ∂(stepLaw δ) = δ⁻¹ * ∫ r in (0 : ℝ)..δ, G r := by
  rw [stepLaw, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 hδ).le,
    integral_map measurable_coe_circle.aemeasurable hG.aestronglyMeasurable,
    intervalIntegral.integral_of_le hδ.le, smul_eq_mul]

/-! ### Replacing one coordinate -/

theorem measurable_update (l : L) : Measurable fun p : UnitAddTorus L × UnitAddCircle ↦
    Function.update p.1 l p.2 := by
  refine Measurable.of_eval fun l' ↦ ?_
  rcases eq_or_ne l' l with rfl | h
  · simpa using measurable_snd
  · have e : (fun p : UnitAddTorus L × UnitAddCircle ↦ Function.update p.1 l p.2 l') =
        fun p ↦ p.1 l' := funext fun p ↦ Function.update_of_ne h _ _
    rw [e]
    exact (measurable_pi_apply l').comp measurable_fst

/-- An independent replacement of one coordinate preserves a product law. -/
theorem measurePreserving_update (u : Measure UnitAddCircle) [IsProbabilityMeasure u] (l : L) :
    MeasurePreserving (fun p : UnitAddTorus L × UnitAddCircle ↦ Function.update p.1 l p.2)
      ((Measure.pi fun _ ↦ u).prod u) (Measure.pi fun _ ↦ u) := by
  refine ⟨measurable_update l, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_update l) (MeasurableSet.univ_pi hs)]
  have h : (fun p : UnitAddTorus L × UnitAddCircle ↦ Function.update p.1 l p.2) ⁻¹'
      (univ.pi s) = (univ.pi (Function.update s l univ)) ×ˢ s l := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun l' ↦ ?_, by simpa using h l⟩
      rcases eq_or_ne l' l with rfl | hl
      · simp
      · simpa [Function.update_of_ne hl] using h l'
    · rintro ⟨h1, h2⟩ l'
      rcases eq_or_ne l' l with rfl | hl
      · simpa using h2
      · simpa [Function.update_of_ne hl] using h1 l'
  rw [h, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ u (s i)) (Finset.mem_univ l)]
  rw [Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-! ### A law with a continuous density -/

/-- There is a continuous probability density supported in a small box. -/
theorem exists_density (L : Type*) [Fintype L] [DecidableEq L] {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : UnitAddTorus L → ℝ, Continuous k ∧ (∀ y, 0 ≤ k y) ∧ ∫ y, k y = 1 ∧
      ∀ y, k y ≠ 0 → y ∈ smallBox L δ := by
  let U : Set (UnitAddTorus L) := univ.pi fun _ ↦ ((↑) : ℝ → UnitAddCircle) '' Ioo 0 δ
  have hU : IsOpen U := isOpen_set_pi finite_univ fun _ _ ↦
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  let p : UnitAddTorus L := fun _ ↦ ((δ / 2 : ℝ) : UnitAddCircle)
  have hp : p ∈ U := fun _ _ ↦ ⟨δ / 2, ⟨by positivity, by linarith⟩, rfl⟩
  obtain ⟨k, hk0, hk1, hk2⟩ := exists_continuous_zero_one_of_isClosed (s := Uᶜ) (t := {p})
    hU.isClosed_compl isClosed_singleton (disjoint_singleton_right.2 fun h ↦ h hp)
  have hpos : 0 < ∫ y, k y := k.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun y ↦ (hk2 y).1) (x := p) (by
      rw [hk1 (mem_singleton p)]; exact one_ne_zero)
  refine ⟨fun y ↦ (∫ y, k y)⁻¹ * k y, continuous_const.mul k.continuous,
    fun y ↦ mul_nonneg (inv_pos.2 hpos).le (hk2 y).1, ?_, fun y hy ↦ ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · have h1 : y ∈ U := by
      by_contra h
      have h0 : k y = 0 := hk0 h
      exact hy (by simp only [h0, mul_zero])
    intro l
    obtain ⟨r, hr, h2⟩ := h1 l (mem_univ l)
    exact ⟨r, hr.1.le, hr.2.le, h2.symm⟩

/-- The law with the density `k`. -/
def densityLaw (k : UnitAddTorus L → ℝ) : Measure (UnitAddTorus L) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (k y)

theorem integral_densityLaw {k : UnitAddTorus L → ℝ} (hk : Continuous k) (hk0 : ∀ y, 0 ≤ k y)
    (H : UnitAddTorus L → ℝ) : ∫ s, H s ∂(densityLaw k) = ∫ s, k s * H s := by
  rw [densityLaw, integral_withDensity_eq_integral_toReal_smul
    (hk.measurable.ennreal_ofReal) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by
    simp only [ENNReal.toReal_ofReal (hk0 s), smul_eq_mul])

theorem isProbabilityMeasure_densityLaw {k : UnitAddTorus L → ℝ} (hk : Continuous k)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y = 1) : IsProbabilityMeasure (densityLaw k) := by
  constructor
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous hk)
      (Eventually.of_forall hk0), hk1, ENNReal.ofReal_one]

/-- The average of a bounded function over shifts with a continuous density is continuous. -/
theorem continuous_integral_densityLaw {k : UnitAddTorus L → ℝ} (hk : Continuous k)
    (hk0 : ∀ y, 0 ≤ k y) {H : UnitAddTorus L → ℝ} (hH : Measurable H) {C : ℝ}
    (hC : ∀ y, |H y| ≤ C) : Continuous fun y ↦ ∫ s, H (y + s) ∂(densityLaw k) := by
  have h1 : ∀ y, ∫ s, H (y + s) ∂(densityLaw k) = ∫ z, k (z - y) * H z := fun y ↦ by
    rw [integral_densityLaw hk hk0 fun s ↦ H (y + s)]
    have h := integral_add_left_eq_self (μ := (volume : Measure (UnitAddTorus L)))
      (fun z ↦ k (z - y) * H z) y
    simpa only [add_sub_cancel_left] using h
  simp only [h1]
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace k).exists_bound_of_continuous hk
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine continuous_of_dominated (F := fun y z ↦ k (z - y) * H z) (bound := fun _ ↦ M * C)
    (fun y ↦ ?_) (fun y ↦ Eventually.of_forall fun z ↦ ?_) (integrable_const _)
    (Eventually.of_forall fun z ↦ ?_)
  · exact ((hk.comp (continuous_id.sub continuous_const)).measurable.mul hH).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hM _) (hC z) (abs_nonneg _) hM0
  · exact (hk.comp (continuous_const.sub continuous_id)).mul continuous_const

/-! ### The interpolation -/

/-- The average of a continuous function over shifts with a probability law is continuous. -/
theorem continuous_integral_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {G : UnitAddTorus L → ℝ} (hG : Continuous G) {Z : Type*}
    [TopologicalSpace Z] [FirstCountableTopology Z] {σ : Z → Ω → UnitAddTorus L}
    (hσ : ∀ z, Measurable (σ z)) (hσc : ∀ ω, Continuous fun z ↦ σ z ω) :
    Continuous fun z ↦ ∫ ω, G (σ z ω) ∂P := by
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace G).exists_bound_of_continuous hG
  exact continuous_of_dominated (F := fun z ω ↦ G (σ z ω)) (bound := fun _ ↦ M)
    (fun z ↦ (hG.measurable.comp (hσ z)).aestronglyMeasurable)
    (fun z ↦ Eventually.of_forall fun ω ↦ hM _) (integrable_const _)
    (Eventually.of_forall fun ω ↦ hG.comp (hσc ω))

theorem add_shift_update (y s : UnitAddTorus L) (l : L) (h : ℝ) (t : UnitAddCircle) :
    y + shift l h + Function.update s l t = y + Function.update s l (t + h) := by
  funext l'
  rcases eq_or_ne l' l with rfl | hl
  · simp only [Pi.add_apply, shift, Pi.single_eq_same, Function.update_self]; abel
  · simp only [Pi.add_apply, shift, Pi.single_eq_of_ne hl, Function.update_of_ne hl, add_zero]

/-- The average over a uniform step is differentiable, and the derivative is a difference
quotient. -/
theorem hasDerivAt_integral_step {δ : ℝ} (hδ : 0 < δ) {G : UnitAddTorus L → ℝ}
    (hG : Continuous G) (l : L) (y : UnitAddTorus L) :
    HasDerivAt (fun h : ℝ ↦ ∫ s, G (y + shift l h + s) ∂(Measure.pi fun _ ↦ stepLaw δ))
      (∫ s, δ⁻¹ * (G (y + Function.update s l 0 + shift l δ) - G (y + Function.update s l 0))
        ∂(Measure.pi fun _ ↦ stepLaw δ)) 0 := by
  have hu := isProbabilityMeasure_stepLaw hδ
  set P : Measure (UnitAddTorus L) := Measure.pi fun _ ↦ stepLaw δ with hP
  let g : UnitAddCircle → ℝ := fun t ↦ ∫ s, G (y + Function.update s l t) ∂P
  have hupd : ∀ t : UnitAddCircle, Measurable fun s : UnitAddTorus L ↦
      y + Function.update s l t := fun t ↦
    measurable_const.add ((measurable_update l).comp (measurable_id.prodMk measurable_const))
  have hg : Continuous g := continuous_integral_shift P hG hupd fun s ↦
    continuous_const.add (continuous_const.update l continuous_id)
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace G).exists_bound_of_continuous hG
  -- the average as an integral over an interval
  have h1 : ∀ h : ℝ, ∫ s, G (y + shift l h + s) ∂P =
      δ⁻¹ * ((∫ r in (0 : ℝ)..(h + δ), g r) - ∫ r in (0 : ℝ)..h, g r) := by
    intro h
    have hGm : Measurable fun s : UnitAddTorus L ↦ G (y + shift l h + s) :=
      (hG.comp (continuous_const.add continuous_id)).measurable
    have hmp := measurePreserving_update (stepLaw δ) l
    have e1 : ∫ s, G (y + shift l h + s) ∂P = ∫ p : UnitAddTorus L × UnitAddCircle,
        G (y + Function.update p.1 l (p.2 + h)) ∂(P.prod (stepLaw δ)) := by
      have e := integral_map hmp.measurable.aemeasurable
        (hGm.aestronglyMeasurable (μ := ((Measure.pi fun _ ↦ stepLaw δ).prod (stepLaw δ)).map
          fun p : UnitAddTorus L × UnitAddCircle ↦ Function.update p.1 l p.2))
      rw [hmp.map_eq] at e
      simp only [add_shift_update] at e
      exact e
    have hint : Integrable (fun p : UnitAddTorus L × UnitAddCircle ↦
        G (y + Function.update p.1 l (p.2 + h))) (P.prod (stepLaw δ)) := by
      refine Integrable.of_bound (C := M) ?_ (Eventually.of_forall fun p ↦ hM _)
      exact (hG.measurable.comp (measurable_const.add ((measurable_update l).comp
        (measurable_fst.prodMk (measurable_snd.add measurable_const))))).aestronglyMeasurable
    have hgc : Continuous fun t : UnitAddCircle ↦ g (t + h) :=
      hg.comp (continuous_id.add continuous_const)
    rw [e1, integral_prod_symm _ hint]
    change ∫ t, g (t + h) ∂(stepLaw δ) = _
    rw [integral_stepLaw hδ hgc]
    congr 1
    have e2 : ∀ r : ℝ, g ((r : UnitAddCircle) + h) = g ((r + h : ℝ) : UnitAddCircle) := fun r ↦ by
      rw [AddCircle.coe_add]
    have hgr : Continuous fun r : ℝ ↦ g r := hg.comp (AddCircle.continuous_mk' 1)
    simp only [e2]
    rw [intervalIntegral.integral_comp_add_right (fun r : ℝ ↦ g r) h, zero_add, add_comm δ h]
    exact (intervalIntegral.integral_interval_sub_left (hgr.intervalIntegrable _ _)
      (hgr.intervalIntegrable _ _)).symm
  have hgr : Continuous fun r : ℝ ↦ g r := hg.comp (AddCircle.continuous_mk' 1)
  have h2 : ∀ x : ℝ, HasDerivAt (fun h : ℝ ↦ ∫ r in (0 : ℝ)..h, g r) (g x) x := fun x ↦
    (hgr.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h3 : HasDerivAt (fun h : ℝ ↦ ∫ r in (0 : ℝ)..(h + δ), g r) (g ((0 + δ : ℝ))) 0 :=
    (h2 (0 + δ)).comp_add_const 0 δ
  simp only [h1]
  refine ((h3.sub (h2 0)).const_mul δ⁻¹).congr_deriv ?_
  have hi : ∀ t : UnitAddCircle, Integrable (fun s ↦ G (y + Function.update s l t)) P := fun t ↦
    Integrable.of_bound (hG.measurable.comp (hupd t)).aestronglyMeasurable M
      (Eventually.of_forall fun s ↦ hM _)
  have h4 : ∀ s : UnitAddTorus L, y + Function.update s l 0 + shift l δ =
      y + Function.update s l (δ : UnitAddCircle) := fun s ↦ by
    rw [add_right_comm, add_shift_update, zero_add]
  simp only [h4]
  rw [integral_const_mul, integral_sub (hi _) (hi _), zero_add, AddCircle.coe_zero]

/-! ### The laws of the shifts -/

theorem isClosed_smallBox (δ : ℝ) : IsClosed (smallBox L δ) := by
  have : smallBox L δ = univ.pi fun _ ↦ ((↑) : ℝ → UnitAddCircle) '' Icc 0 δ := by
    ext s
    simp only [smallBox, mem_ofPred_eq, mem_univ_pi, mem_image, mem_Icc]
    exact forall_congr' fun l ↦ exists_congr fun r ↦ by rw [and_assoc, eq_comm (a := s l)]
  rw [this]
  exact isClosed_set_pi fun _ _ ↦ (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed

/-- The law of `τ s + t` for a uniform step `s` and an independent shift `t` of density `k`. -/
def shiftLaw (δ : ℝ) (k : UnitAddTorus L → ℝ) (τ : UnitAddTorus L → UnitAddTorus L) :
    Measure (UnitAddTorus L) :=
  ((Measure.pi fun _ ↦ stepLaw δ).prod (densityLaw k)).map fun p ↦ τ p.1 + p.2

theorem measurable_shiftMap {τ : UnitAddTorus L → UnitAddTorus L} (hτ : Measurable τ) :
    Measurable fun p : UnitAddTorus L × UnitAddTorus L ↦ τ p.1 + p.2 :=
  (hτ.comp measurable_fst).add measurable_snd

theorem isProbabilityMeasure_shiftLaw {δ : ℝ} (hδ : 0 < δ) {k : UnitAddTorus L → ℝ}
    (hk : Continuous k) (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y = 1)
    {τ : UnitAddTorus L → UnitAddTorus L} (hτ : Measurable τ) :
    IsProbabilityMeasure (shiftLaw δ k τ) := by
  have := isProbabilityMeasure_stepLaw hδ
  have := isProbabilityMeasure_densityLaw hk hk0 hk1
  constructor
  rw [shiftLaw, Measure.map_apply (measurable_shiftMap hτ) MeasurableSet.univ, preimage_univ,
    measure_univ]

theorem ae_shiftLaw {δ : ℝ} (hδ : 0 < δ) {k : UnitAddTorus L → ℝ} (hk : Continuous k)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y = 1) (hks : ∀ y, k y ≠ 0 → y ∈ smallBox L δ)
    {τ : UnitAddTorus L → UnitAddTorus L} (hτ : Measurable τ)
    (hτs : ∀ s ∈ smallBox L δ, τ s ∈ smallBox L δ) :
    ∀ᵐ σ ∂(shiftLaw δ k τ), σ ∈ smallBox L (2 * δ) := by
  have := isProbabilityMeasure_stepLaw hδ
  have := isProbabilityMeasure_densityLaw hk hk0 hk1
  have ha1 : ∀ᵐ s ∂(Measure.pi fun _ : L ↦ stepLaw δ), s ∈ smallBox L δ := by
    have : ∀ᵐ s ∂(Measure.pi fun _ : L ↦ stepLaw δ),
        ∀ l, ∃ r : ℝ, 0 ≤ r ∧ r ≤ δ ∧ s l = (r : UnitAddCircle) :=
      ae_all_iff.2 fun l ↦ (Measure.quasiMeasurePreserving_eval (fun _ ↦ stepLaw δ) l).ae
        (ae_stepLaw δ)
    exact this
  have ha2 : ∀ᵐ s ∂(densityLaw k), s ∈ smallBox L δ := by
    rw [densityLaw, ae_withDensity_iff hk.measurable.ennreal_ofReal]
    exact Eventually.of_forall fun s hs ↦ hks s fun h ↦ hs (by rw [h, ENNReal.ofReal_zero])
  refine (ae_map_iff (p := fun σ ↦ σ ∈ smallBox L (2 * δ))
    (measurable_shiftMap hτ).aemeasurable (isClosed_smallBox _).measurableSet).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha1,
    Measure.quasiMeasurePreserving_snd.ae ha2] with p hp1 hp2 l
  obtain ⟨r, h0, h1, h2⟩ := hτs _ hp1 l
  obtain ⟨r', h0', h1', h2'⟩ := hp2 l
  exact ⟨r + r', by linarith, by linarith, by rw [Pi.add_apply, h2, h2', AddCircle.coe_add]⟩

theorem abs_comp_cell_le (f : (L → ZMod N) → ℝ) (y : UnitAddTorus L) :
    |f (cell N y)| ≤ ∑ x, ‖f x‖ :=
  Finset.single_le_sum (f := fun x ↦ ‖f x‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)

/-- The average over the law of the shift as an iterated integral. -/
theorem integral_shiftLaw {δ : ℝ} (hδ : 0 < δ) {k : UnitAddTorus L → ℝ} (hk : Continuous k)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y = 1) (f : (L → ZMod N) → ℝ)
    {τ : UnitAddTorus L → UnitAddTorus L} (hτ : Measurable τ) (y : UnitAddTorus L) :
    ∫ σ, f (cell N (y + σ)) ∂(shiftLaw δ k τ) =
      ∫ s, ∫ t, f (cell N (y + τ s + t)) ∂(densityLaw k) ∂(Measure.pi fun _ ↦ stepLaw δ) := by
  have := isProbabilityMeasure_stepLaw hδ
  have := isProbabilityMeasure_densityLaw hk hk0 hk1
  have hm := measurable_shiftMap hτ
  have hm2 : Measurable fun σ : UnitAddTorus L ↦ f (cell N (y + σ)) :=
    (measurable_comp_cell f).comp (measurable_const.add measurable_id)
  rw [shiftLaw, integral_map hm.aemeasurable hm2.aestronglyMeasurable]
  have hint : Integrable (fun p : UnitAddTorus L × UnitAddTorus L ↦
      f (cell N (y + (τ p.1 + p.2)))) ((Measure.pi fun _ ↦ stepLaw δ).prod (densityLaw k)) :=
    Integrable.of_bound (hm2.comp hm).aestronglyMeasurable _
      (Eventually.of_forall fun p ↦ abs_comp_cell_le f _)
  rw [integral_prod _ hint]
  simp only [add_assoc]

/-- The difference of the averages of `f` over a map and over its translate by one step. -/
theorem integral_hop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : (L → ZMod N) → ℝ) (l : L) (A B : Ω → L → ZMod N) (hB : Measurable B)
    (hAB : ∀ t, A t = B t + Pi.single l 1) :
    (N : ℝ) * ((∫ t, f (A t) ∂μ) - ∫ t, f (B t) ∂μ) = ∫ t, hop l f (B t) ∂μ := by
  have hi : ∀ f : (L → ZMod N) → ℝ, Integrable (fun t ↦ f (B t)) μ := fun f ↦
    Integrable.of_bound ((measurable_of_finite f).comp hB).aestronglyMeasurable (∑ x, ‖f x‖)
      (Eventually.of_forall fun t ↦ Finset.single_le_sum (f := fun x ↦ ‖f x‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _))
  have hi1 : Integrable (fun t ↦ f (B t + Pi.single l 1)) μ := hi fun x ↦ f (x + Pi.single l 1)
  obtain rfl : A = fun t ↦ B t + Pi.single l 1 := funext hAB
  rw [← integral_sub hi1 (hi f), ← integral_const_mul]
  rfl

theorem cell_add_shift (y : UnitAddTorus L) (l : L) {δ : ℝ} (hδ : δ = 1 / N) :
    cell N (y + shift l δ) = cell N y + Pi.single l 1 := by
  subst hδ
  have e2 := gridPoint_add_single (N := N) (0 : L → ZMod N) l
  have e3 : gridPoint (0 : L → ZMod N) = 0 := funext fun _ ↦ map_zero _
  rw [zero_add, e3, zero_add] at e2
  rw [← e2, cell_add_gridPoint]

/-- The average of `f (cell (y + t))` over the shifts `t` of density `k`. -/
def smear (k : UnitAddTorus L → ℝ) (f : (L → ZMod N) → ℝ) (y : UnitAddTorus L) : ℝ :=
  ∫ t, f (cell N (y + t)) ∂(densityLaw k)

theorem measurable_cell_add (z : UnitAddTorus L) :
    Measurable fun t : UnitAddTorus L ↦ cell N (z + t) :=
  Measurable.of_eval fun l ↦ (measurable_of_countable fun n : ℤ ↦ (n : ZMod N)).comp
    ((measurable_pi_apply l).comp ((measurable_cellInt N).comp
      (measurable_const.add measurable_id)))

/-- A step by `1 / N` is a step of the grid. -/
theorem hop_step {k : UnitAddTorus L → ℝ} (hk : Continuous k) (hk0 : ∀ y, 0 ≤ k y)
    (hk1 : ∫ y, k y = 1) (f : (L → ZMod N) → ℝ) (l : L) {δ : ℝ} (hδ : δ = 1 / N)
    (z : UnitAddTorus L) :
    δ⁻¹ * (smear k f (z + shift l δ) - smear k f z) = smear k (hop l f) z := by
  have := isProbabilityMeasure_densityLaw hk hk0 hk1
  have e4 : δ⁻¹ = N := by rw [hδ, one_div, inv_inv]
  rw [e4]
  exact integral_hop (densityLaw k) f l (fun t ↦ cell N (z + shift l δ + t))
    (fun t ↦ cell N (z + t)) (measurable_cell_add z) fun t ↦ by
      rw [add_right_comm]; exact cell_add_shift _ l hδ

/-- The average of a continuous function over a uniform step. -/
def stepAverage (δ : ℝ) (G : UnitAddTorus L → ℝ) (y : UnitAddTorus L) : ℝ :=
  ∫ s, G (y + s) ∂(Measure.pi fun _ : L ↦ stepLaw δ)

/-- The average over a uniform step in all coordinates but one. -/
def stepAverageOff (δ : ℝ) (l : L) (G : UnitAddTorus L → ℝ) (y : UnitAddTorus L) : ℝ :=
  ∫ s, G (y + Function.update s l 0) ∂(Measure.pi fun _ : L ↦ stepLaw δ)

theorem continuous_stepAverage {δ : ℝ} (hδ : 0 < δ) {G : UnitAddTorus L → ℝ}
    (hG : Continuous G) : Continuous (stepAverage δ G) := by
  have := isProbabilityMeasure_stepLaw hδ
  exact continuous_integral_shift _ hG (fun y ↦ measurable_const.add measurable_id)
    fun s ↦ continuous_id.add continuous_const

theorem continuous_stepAverageOff {δ : ℝ} (hδ : 0 < δ) (l : L) {G : UnitAddTorus L → ℝ}
    (hG : Continuous G) : Continuous (stepAverageOff δ l G) := by
  have := isProbabilityMeasure_stepLaw hδ
  exact continuous_integral_shift _ hG (fun y ↦ measurable_const.add
    ((measurable_update l).comp (measurable_id.prodMk measurable_const)))
      fun s ↦ continuous_id.add continuous_const

theorem hasDerivAt_stepAverage {δ : ℝ} (hδ : 0 < δ) {G G' : UnitAddTorus L → ℝ}
    (hG : Continuous G) (l : L) (h : ∀ z, δ⁻¹ * (G (z + shift l δ) - G z) = G' z)
    (y : UnitAddTorus L) :
    HasDerivAt (fun h : ℝ ↦ stepAverage δ G (y + shift l h)) (stepAverageOff δ l G' y) 0 := by
  have h1 := hasDerivAt_integral_step hδ hG l y
  simp only [h] at h1
  exact h1

theorem continuous_smear {k : UnitAddTorus L → ℝ} (hk : Continuous k) (hk0 : ∀ y, 0 ≤ k y)
    (f : (L → ZMod N) → ℝ) : Continuous (smear k f) := by
  have h := continuous_integral_densityLaw hk hk0 (H := fun y ↦ f (cell N y))
    (measurable_comp_cell f) (abs_comp_cell_le f)
  exact h

/-- The average over a uniform step of a smeared function is `C¹`. -/
theorem isC1_average_smear {k : UnitAddTorus L → ℝ} (hk : Continuous k) (hk0 : ∀ y, 0 ≤ k y)
    (hk1 : ∫ y, k y = 1) (f : (L → ZMod N) → ℝ) {δ : ℝ} (hδN : δ = 1 / N) :
    IsC1 (stepAverage δ (smear k f)) ∧
      ∀ l, pderiv l (stepAverage δ (smear k f)) = stepAverageOff δ l (smear k (hop l f)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos _)
  have hδ : 0 < δ := by rw [hδN]; positivity
  have hG : ∀ f : (L → ZMod N) → ℝ, Continuous (smear k f) := continuous_smear hk hk0
  exact IsC1.of_hasDerivAt (φ' := fun l ↦ stepAverageOff δ l (smear k (hop l f)))
    (continuous_stepAverage hδ (hG f))
    (fun l y ↦ hasDerivAt_stepAverage hδ (hG f) l (hop_step hk hk0 hk1 f l hδN) y)
    fun l ↦ continuous_stepAverageOff hδ l (hG _)

/-- **Smooth interpolation.** There are laws `P`, `P' l` of small shifts such that for every
function `f` on the grid the average of `f (cell (y + σ))` over `P` is `C¹` in `y`, with derivatives
the averages of the difference quotients of `f` over `P' l`. -/
theorem exists_interpolation (L : Type*) [Fintype L] [DecidableEq L] (N : ℕ) [NeZero N] :
    ∃ (P : Measure (UnitAddTorus L)) (P' : L → Measure (UnitAddTorus L)),
      IsProbabilityMeasure P ∧ (∀ l, IsProbabilityMeasure (P' l)) ∧
      (∀ᵐ σ ∂P, σ ∈ smallBox L (2 / N)) ∧ (∀ l, ∀ᵐ σ ∂(P' l), σ ∈ smallBox L (2 / N)) ∧
      ∀ f : (L → ZMod N) → ℝ, IsC1 (fun y ↦ ∫ σ, f (cell N (y + σ)) ∂P) ∧
        ∀ l y, pderiv l (fun y ↦ ∫ σ, f (cell N (y + σ)) ∂P) y =
          ∫ σ, hop l f (cell N (y + σ)) ∂(P' l) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos _)
  have hδ : 0 < 1 / (N : ℝ) := by positivity
  obtain ⟨k, hk, hk0, hk1, hks⟩ := exists_density L hδ
  have hτ : ∀ l, Measurable fun s : UnitAddTorus L ↦ Function.update s l (0 : UnitAddCircle) :=
    fun l ↦ (measurable_update l).comp (measurable_id.prodMk measurable_const)
  have h2 : (2 : ℝ) / N = 2 * (1 / N) := by ring
  refine ⟨shiftLaw (1 / N) k id, fun l ↦ shiftLaw (1 / N) k fun s ↦ Function.update s l 0,
    isProbabilityMeasure_shiftLaw hδ hk hk0 hk1 measurable_id,
    fun l ↦ isProbabilityMeasure_shiftLaw hδ hk hk0 hk1 (hτ l), ?_, fun l ↦ ?_, fun f ↦ ?_⟩
  · rw [h2]; exact ae_shiftLaw hδ hk hk0 hk1 hks measurable_id fun s hs ↦ hs
  · rw [h2]
    refine ae_shiftLaw hδ hk hk0 hk1 hks (hτ l) fun s hs l' ↦ ?_
    rcases eq_or_ne l' l with rfl | h
    · exact ⟨0, le_rfl, hδ.le, by rw [Function.update_self, AddCircle.coe_zero]⟩
    · rw [Function.update_of_ne h]; exact hs l'
  have h0 : (fun y ↦ ∫ σ, f (cell N (y + σ)) ∂(shiftLaw (1 / N) k id)) =
      stepAverage (1 / (N : ℝ)) (smear k f) := funext fun y ↦
    integral_shiftLaw hδ hk hk0 hk1 f measurable_id y
  have h3 := isC1_average_smear hk hk0 hk1 f (δ := 1 / (N : ℝ)) rfl
  rw [h0]
  refine ⟨h3.1, fun l y ↦ ?_⟩
  rw [h3.2 l]
  exact (integral_shiftLaw hδ hk hk0 hk1 (hop l f) (hτ l) y).symm

end LGT.Digitization

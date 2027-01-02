/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelCoupling
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Constraints for labels with small sets

Let `Y` be a metric space with a probability measure, `F ≥ 0` a square-integrable function on `Y^I`,
and `A` an open condition on finitely many of the variables. Replace `Y` by finitely many labels
`x` with sets `s x ⊆ Y`, and let the labels satisfy the condition if all elements of their sets do.

`LGT.exists_setLIntegral_le`: **if the sets of all but a small part of the labels are small, the
mean of the condition for the labels is at least that for `F` up to `ε`.** The size that is needed
depends on `F`, `A` and `ε`, not on the labels.

*Proof.* The function `F²` may be replaced by a bounded one. The condition fails for the labels
where it holds for `F` only if one of the sets is not small, or if the point is near to the
complement of `A`.
-/

open MeasureTheory Function Finset Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT

/-- A bounded function with nearly the same integral. -/
theorem exists_lintegral_min_ge {Z : Type*} [MeasurableSpace Z] {π : Measure Z} {u : Z → ℝ≥0∞}
    (hu : Measurable u) (h : ∫⁻ z, u z ∂π ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ n : ℕ, ∫⁻ z, u z ∂π ≤ ∫⁻ z, min (u z) n ∂π + ε := by
  have h1 : ∫⁻ z, u z ∂π = ⨆ n : ℕ, ∫⁻ z, min (u z) n ∂π := by
    rw [← lintegral_iSup (fun n ↦ hu.min measurable_const)
      fun m n hmn z ↦ min_le_min_left _ (Nat.cast_le.2 hmn)]
    refine lintegral_congr fun z ↦ ?_
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have h2 : Tendsto (fun n : ℕ ↦ ∫⁻ z, min (u z) n ∂π) atTop (𝓝 (∫⁻ z, u z ∂π)) := by
    rw [h1]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono fun z ↦
      min_le_min_left _ (Nat.cast_le.2 hmn)
  by_cases h0 : ∫⁻ z, u z ∂π = 0
  · exact ⟨0, by rw [h0]; exact bot_le⟩
  · obtain ⟨n, hn⟩ := (h2.eventually (lt_mem_nhds (ENNReal.sub_lt_self h h0 hε))).exists
    exact ⟨n, tsub_le_iff_right.1 hn.le⟩

variable {I Y : Type*} [Fintype I] [PseudoMetricSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

/-- The points near to the complement of an open condition have small measure. -/
theorem exists_measure_margin_le {r : ℕ} (u : Fin r → I) {A : Set (Fin r → Y)} (hA : IsOpen A)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ (Measure.pi fun _ : I ↦ μ)
      {U | U ∘ u ∈ A ∧ Metric.infEDist (U ∘ u) Aᶜ ≤ ENNReal.ofReal (2 * δ)} ≤ ε := by
  have hev : Continuous fun U : I → Y ↦ U ∘ u := continuous_pi fun i ↦ continuous_apply _
  set T : ℕ → Set (I → Y) := fun n ↦
    {U | U ∘ u ∈ A ∧ Metric.infEDist (U ∘ u) Aᶜ ≤ ENNReal.ofReal (2 * (1 / (n + 1)))} with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n ↦ (hA.preimage hev).measurableSet.inter
    (isClosed_le (Metric.continuous_infEDist.comp hev) continuous_const).measurableSet
  have hanti : Antitone T := fun m n hmn U hU ↦ ⟨hU.1, hU.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div hmn) two_pos.le))⟩
  have h0 : ⋂ n, T n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun U hU ↦ ?_
    have h1 : 0 < Metric.infEDist (U ∘ u) Aᶜ := by
      rw [Metric.infEDist_pos_iff_notMem_closure, hA.isClosed_compl.closure_eq]
      exact fun h ↦ h (Set.mem_iInter.1 hU 0).1
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at h3
      have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp h3
      rwa [ENNReal.ofReal_zero] at h4
    obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds h1)).exists
    exact absurd (Set.mem_iInter.1 hU n).2 (not_le.2 hn)
  have h1 := tendsto_measure_iInter_atTop (μ := Measure.pi fun _ : I ↦ μ)
    (fun n ↦ (hTm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [h0, measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  exact ⟨1 / (n + 1), by positivity, hn⟩

omit [BorelSpace Y] in
/-- The bound for given labels `x`. -/
theorem lintegral_piKernel_le {X : Type} (F : (I → Y) → ℝ≥0∞) {r : ℕ} (u : Fin r → I)
    {A : Set (Fin r → Y)} (n : ℕ) (κ : X → Measure Y) [∀ x, IsProbabilityMeasure (κ x)]
    {s : X → Set Y} (hs : ∀ x, ∀ᵐ y ∂κ x, y ∈ s x) {δ δ₁ : ℝ} (hδ0 : δ ≤ δ₁)
    (hTm : MeasurableSet
      {U : I → Y | U ∘ u ∈ A ∧ Metric.infEDist (U ∘ u) Aᶜ ≤ ENNReal.ofReal (2 * δ₁)}) (x : I → X) :
    ∫⁻ U, {U : I → Y | U ∘ u ∈ A}.indicator (fun U ↦ min (F U ^ 2) n) U ∂piKernel κ x ≤
      {x : I → X | ∀ v : Fin r → Y, (∀ i, v i ∈ s (x (u i))) → v ∈ A}.indicator
          (fun x ↦ condRoot κ F x ^ 2) x +
        (n * piKernel κ x
            {U | U ∘ u ∈ A ∧ Metric.infEDist (U ∘ u) Aᶜ ≤ ENNReal.ofReal (2 * δ₁)} +
          {x : I → X | ∃ i, ¬ ∃ y, s (x (u i)) ⊆ Metric.ball y δ}.indicator
            (fun _ ↦ (n : ℝ≥0∞)) x) := by
  set S : Set (I → X) := {x | ∀ v : Fin r → Y, (∀ i, v i ∈ s (x (u i))) → v ∈ A} with hS
  set T : Set (I → Y) := {U | U ∘ u ∈ A ∧ Metric.infEDist (U ∘ u) Aᶜ ≤ ENNReal.ofReal (2 * δ₁)}
    with hT
  set R : Set (I → X) := {x | ∃ i, ¬ ∃ y, s (x (u i)) ⊆ Metric.ball y δ} with hR
  by_cases hxS : x ∈ S
  · rw [Set.indicator_of_mem hxS, sq_condRoot]
    refine le_add_right (lintegral_mono fun U ↦ ?_)
    exact (Set.indicator_le_self' (fun _ _ ↦ bot_le) U).trans (min_le_left _ _)
  · refine le_add_left ?_
    by_cases hxR : x ∈ R
    · rw [Set.indicator_of_mem hxR]
      refine le_add_left ((lintegral_mono (g := fun _ ↦ (n : ℝ≥0∞)) fun U ↦ ?_).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one]))
      exact (Set.indicator_le_self' (fun _ _ ↦ bot_le) U).trans (min_le_right _ _)
    · refine le_add_right ?_
      rw [← lintegral_indicator_const hTm]
      have h4 : ∀ᵐ U ∂piKernel κ x, ∀ i, U i ∈ s (x i) := ae_all_iff.2 fun i ↦
        (Measure.quasiMeasurePreserving_eval (fun i ↦ κ (x i)) i).ae (hs (x i))
      refine lintegral_mono_ae (h4.mono fun U hU ↦ ?_)
      by_cases hUA : U ∘ u ∈ A
      · have h5 : U ∈ T := by
          refine ⟨hUA, ?_⟩
          rw [hS, Set.mem_ofPred_eq] at hxS
          push Not at hxS
          obtain ⟨v, hv, hvA⟩ := hxS
          refine (Metric.infEDist_le_edist_of_mem hvA).trans ?_
          rw [edist_pi_le_iff]
          intro i
          have h6 : ∃ y, s (x (u i)) ⊆ Metric.ball y δ := by
            by_contra h
            exact hxR ⟨i, h⟩
          obtain ⟨y, hy⟩ := h6
          have h7 := hy (hU (u i))
          have h8 := hy (hv i)
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          have h9 := dist_triangle_right (U (u i)) (v i) y
          rw [Metric.mem_ball] at h7 h8
          rw [comp_apply]
          linarith
        rw [Set.indicator_of_mem h5, Set.indicator_of_mem (show U ∈ {U | U ∘ u ∈ A} from hUA)]
        exact min_le_right _ _
      · rw [Set.indicator_of_notMem (show U ∉ {U | U ∘ u ∈ A} from hUA)]
        exact bot_le

/-- **The mean of a condition for labels with small sets.** See the module docstring. -/
theorem exists_setLIntegral_le {F : (I → Y) → ℝ≥0∞} (hF : Measurable F)
    (hN : ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) {r : ℕ} (u : Fin r → I) {A : Set (Fin r → Y)}
    (hA : IsOpen A) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (X : Type) [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X] (m : Measure X)
      [IsProbabilityMeasure m] (κ : X → Measure Y) [∀ x, IsProbabilityMeasure (κ x)]
      (_ : m.bind κ = μ) (s : X → Set Y) (_ : ∀ x, ∀ᵐ y ∂κ x, y ∈ s x)
      (_ : m {x | ¬ ∃ y, s x ⊆ Metric.ball y δ} ≤ ENNReal.ofReal δ),
      ∫⁻ U in {U | U ∘ u ∈ A}, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≤
        ∫⁻ x in {x | ∀ v : Fin r → Y, (∀ i, v i ∈ s (x (u i))) → v ∈ A}, condRoot κ F x ^ 2
          ∂(Measure.pi fun _ ↦ m) + ε := by
  have hev : Continuous fun U : I → Y ↦ U ∘ u := continuous_pi fun i ↦ continuous_apply _
  have hAm : MeasurableSet {U : I → Y | U ∘ u ∈ A} := (hA.preimage hev).measurableSet
  have h3 : ε / 3 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε, by simp⟩
  obtain ⟨n, hn⟩ := exists_lintegral_min_ge (π := (Measure.pi fun _ ↦ μ).restrict {U | U ∘ u ∈ A})
    (hF.pow_const 2) (ne_top_of_le_ne_top hN (setLIntegral_le_lintegral _ _)) h3
  have hn1 : (n + 1 : ℝ≥0∞) ≠ 0 := by simp
  have hn2 : (n + 1 : ℝ≥0∞) ≠ ∞ := by simp
  obtain ⟨δ₁, hδ₁, hm1⟩ := exists_measure_margin_le (μ := μ) u hA
    (ENNReal.div_ne_zero.2 ⟨h3, hn2⟩ : ε / 3 / (n + 1) ≠ 0)
  obtain ⟨δ₂, hδ₂, hm2⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧
      (n + 1 : ℝ≥0∞) * (r * ENNReal.ofReal δ₂) ≤ ε / 3 := by
    have h4 : Tendsto (fun x : ℝ ↦ (n + 1 : ℝ≥0∞) * (r * ENNReal.ofReal x)) (𝓝[>] 0) (𝓝 0) := by
      have h5 : Tendsto (fun x : ℝ ↦ ENNReal.ofReal x) (𝓝[>] 0) (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      have h6 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h5
        (.inr (ENNReal.natCast_ne_top r))) (.inr hn2)
      simpa using h6
    obtain ⟨x, hx, hx0⟩ := ((h4.eventually (ge_mem_nhds (pos_iff_ne_zero.2 h3))).and
      self_mem_nhdsWithin).exists
    exact ⟨x, hx0, hx⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ hδ0 X _ _ _ m _ κ _ hκ s hs hsmall ↦ ?_⟩
  have hκm : Measurable κ := .of_discrete
  set S : Set (I → X) := {x | ∀ v : Fin r → Y, (∀ i, v i ∈ s (x (u i))) → v ∈ A} with hS
  set T : Set (I → Y) := {U | U ∘ u ∈ A ∧ Metric.infEDist (U ∘ u) Aᶜ ≤ ENNReal.ofReal (2 * δ₁)}
    with hT
  have hTm : MeasurableSet T := hAm.inter
    (isClosed_le (Metric.continuous_infEDist.comp hev) continuous_const).measurableSet
  set R : Set (I → X) := {x | ∃ i, ¬ ∃ y, s (x (u i)) ⊆ Metric.ball y δ} with hR
  have hRm : (Measure.pi fun _ : I ↦ m) R ≤ r * ENNReal.ofReal δ := by
    have h4 : R = ⋃ i : Fin r, (fun x : I → X ↦ x (u i)) ⁻¹'
        {x | ¬ ∃ y, s x ⊆ Metric.ball y δ} := by
      ext x; simp [hR]
    rw [h4]
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    refine (sum_le_card_nsmul _ _ (ENNReal.ofReal δ) fun i _ ↦ ?_).trans (by simp)
    rw [(measurePreserving_eval (fun _ : I ↦ m) (u i)).measure_preimage
      (MeasurableSet.of_discrete).nullMeasurableSet]
    exact hsmall
  have hmin : Measurable fun U ↦ min (F U ^ 2) (n : ℝ≥0∞) := (hF.pow_const 2).min measurable_const
  -- the bound for given labels
  have hpt := lintegral_piKernel_le F u n κ hs (hδ0.trans (min_le_left _ _)) hTm
  have h5 := lintegral_mono (μ := Measure.pi fun _ : I ↦ m) hpt
  rw [lintegral_piKernel hκm hκ (hmin.indicator hAm), lintegral_indicator hAm,
    lintegral_add_left (Measurable.of_discrete), lintegral_indicator MeasurableSet.of_discrete,
    lintegral_add_left (Measurable.of_discrete), lintegral_const_mul _ Measurable.of_discrete,
    lintegral_indicator_const MeasurableSet.of_discrete] at h5
  have h6 : ∫⁻ x, piKernel κ x T ∂(Measure.pi fun _ : I ↦ m) = (Measure.pi fun _ ↦ μ) T := by
    rw [← bind_piKernel hκm hκ, Measure.bind_apply hTm (measurable_piKernel hκm).aemeasurable]
  rw [h6] at h5
  refine hn.trans ((add_le_add_left h5 _).trans ?_)
  have h7 : (n : ℝ≥0∞) * (Measure.pi fun _ ↦ μ) T ≤ ε / 3 := by
    refine (mul_le_mul' (le_self_add (b := 1)) hm1).trans ?_
    rw [ENNReal.mul_div_cancel hn1 hn2]
  have h8 : (n : ℝ≥0∞) * (Measure.pi fun _ : I ↦ m) R ≤ ε / 3 :=
    (mul_le_mul' (le_self_add (b := 1)) (hRm.trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (hδ0.trans (min_le_right _ _))) _))).trans hm2
  calc _ ≤ ∫⁻ x in S, condRoot κ F x ^ 2 ∂(Measure.pi fun _ ↦ m) + (ε / 3 + ε / 3) + ε / 3 := by
        gcongr
    _ = _ := by rw [add_assoc, ENNReal.add_thirds]

end LGT

end

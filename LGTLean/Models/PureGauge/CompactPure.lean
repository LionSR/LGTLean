/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.DensityGain

/-!
# The pure gauge theory of a compact group in the theory with charges

Let `G` be a compact group, `ν` a class density on `G` (`LGT.CompactGroup.IsClassDensity`) and `B` a
set that is invariant under conjugation. In the energy in two fields with the electric energy
`1 - ν*` (`LGT.CompactGroup.densityTwoFieldForm`) let `h = 0`, so there is no field on the links.

`LGT.CompactGroup.lowestDensityEnergy_invariant`: **the lowest energy of the gauge-invariant
functions is that of all functions of the links, for every energy `J ≥ 0` of a charge.** For `ν = 1`
the electric energy is the projection on the functions with flux. For a finite group and the ground
states see `LGTLean/Models/PureGauge/PureInMatter.lean`.

*Proof.* The root of the mean of `f²` over the gauge transformations is gauge invariant, has the
norm of `f`, and no more energy than `f`, by the inequality of Cauchy and Schwarz and since `ν` is
invariant under conjugation.
-/

open MeasureTheory Function Finset
open scoped ENNReal

noncomputable section

namespace LGT.CompactGroup

open GroupElement (gaugeAct)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x : V, Λ.Path x x} {B : Set G} {ν : G → ℝ≥0∞}
  {f : (E → G) → ℝ≥0∞}

variable (μ Λ) in
/-- **The root of the mean of `f²` over the gauge transformations.** -/
def gaugeMean (f : (E → G) → ℝ≥0∞) : (E → G) → ℝ≥0∞ :=
  undress (Λ := Λ) μ fun U : E ⊕ V → G ↦ f fun e ↦ U (.inl e)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] in
theorem measurable_restrict (hf : Measurable f) :
    Measurable fun U : E ⊕ V → G ↦ f fun e ↦ U (.inl e) :=
  hf.comp (measurable_pi_iff.2 fun e ↦ measurable_pi_apply (Sum.inl e))

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem measurable_gaugeMean (hf : Measurable f) : Measurable (gaugeMean μ Λ f) :=
  measurable_undress μ (measurable_restrict hf)

omit [SecondCountableTopology G] [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem gaugeMean_gaugeAct (k : V → G) (W : E → G) :
    gaugeMean μ Λ f (gaugeAct (Λ := Λ) k W) = gaugeMean μ Λ f W := by
  have h1 := (measurePreserving_mul_right (Measure.pi fun _ : V ↦ μ) k).lintegral_comp_emb
    (MeasurableEquiv.mulRight k).measurableEmbedding
    (fun φ ↦ f (gaugeAct (Λ := Λ) φ W) ^ 2)
  unfold gaugeMean undress
  refine congrArg (· ^ (1 / 2 : ℝ)) (Eq.trans (lintegral_congr fun φ ↦ ?_) h1)
  change f (gaugeAct (Λ := Λ) φ (gaugeAct (Λ := Λ) k W)) ^ 2 = _
  rw [GroupElement.gaugeAct_gaugeAct]

omit [SecondCountableTopology G] [DecidableEq V] [DecidableEq E] in
/-- The restriction to the links preserves the measure. -/
theorem measurePreserving_restrict : MeasurePreserving (fun (U : E ⊕ V → G) e ↦ U (.inl e))
    (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
  measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi fun _ : E ⊕ V ↦ μ)

omit [DecidableEq V] [DecidableEq E] in
theorem lintegral_sq_gaugeMean (hf : Measurable f) :
    ∫⁻ W, gaugeMean μ Λ f W ^ 2 ∂(Measure.pi fun _ ↦ μ) = ∫⁻ W, f W ^ 2 ∂Measure.pi fun _ ↦ μ :=
  (lintegral_sq_undress μ (measurable_restrict hf)).trans
    (measurePreserving_restrict.lintegral_comp (hf.pow_const 2))

theorem linkDensityGain_le_gaugeMean (hν : IsClassDensity μ ν) (hf : Measurable f) (e : E) :
    linkDensityGain μ ν e f ≤ linkDensityGain μ ν e (gaugeMean μ Λ f) := by
  refine le_trans (le_of_eq ?_) (densityGain_link_le μ hν (measurable_restrict hf) e)
  have hw : Measurable fun p : (E ⊕ V → G) × G ↦ moveDensity ν (p.1 (.inl e)) p.2 :=
    hν.measurable.comp (measurable_snd.mul ((measurable_pi_apply _).comp measurable_fst).inv)
  have hm : Measurable fun W : E → G ↦ ∫⁻ k, f W * f (Pi.mulSingle e k * W) * ν k ∂μ :=
    (((hf.comp measurable_fst).mul (hf.comp ((measurable_linkAct e).comp measurable_swap))).mul
      (hν.measurable.comp measurable_snd)).lintegral_prod_right'
  rw [linkDensityGain, ← (measurePreserving_restrict (V := V)).lintegral_comp hm, densityGain]
  refine lintegral_congr fun U ↦ ?_
  have h2 := (measurePreserving_mul_right μ (U (.inl e))).lintegral_comp
    (f := fun t ↦ f (fun e ↦ U (.inl e)) * (f fun e' ↦ update U (.inl e) t (.inl e')) *
      moveDensity ν (U (.inl e)) t)
    ((measurable_const.mul ((measurable_restrict hf).comp (measurable_update U))).mul
      (hw.comp measurable_prodMk_left))
  refine Eq.trans (lintegral_congr fun k ↦ ?_) h2
  rw [mulSingle_mul_eq_update, moveDensity, mul_inv_cancel_right]
  congr 3
  funext e'
  by_cases h : e' = e
  · subst h; simp
  · simp [h]

omit [DecidableEq V] [DecidableEq E] in
theorem setLIntegral_le_gaugeMean (hf : Measurable f) {S : Set (E → G)} (hS : MeasurableSet S)
    (h : ∀ (φ : V → G) W, gaugeAct (Λ := Λ) φ W ∈ S → W ∈ S) :
    ∫⁻ W in S, f W ^ 2 ∂(Measure.pi fun _ ↦ μ) ≤
      ∫⁻ W in S, gaugeMean μ Λ f W ^ 2 ∂Measure.pi fun _ ↦ μ := by
  have hr := measurePreserving_restrict (μ := μ) (V := V) (E := E)
  refine le_trans (le_of_eq ?_) (setLIntegral_sq_undress μ (measurable_restrict hf) hS
    (hr.measurable hS) fun φ W hW ↦ h φ W hW)
  exact (hr.setLIntegral_comp_preimage hS (hf.pow_const 2)).symm

omit [SecondCountableTopology G] in
/-- The energy of a gauge-invariant function does not depend on the energy of a charge. -/
theorem densityTwoFieldForm_of_gaugeInvariant {a b J : ℝ} {f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hf : f ∈ gaugeInvariantL2 μ Λ) : densityTwoFieldForm μ ν Λ plaq B a b J 0 f =
      densityTwoFieldForm μ ν Λ plaq B a b 0 0 f := by
  rw [densityTwoFieldForm, densityTwoFieldForm, excitedForm_eq_zero (K := chargeFree μ Λ) fun v ↦
    gaugeInvariantL2_le_chargeFree v hf]
  ring

omit [SecondCountableTopology G] [DecidableEq V] [DecidableEq E] in
/-- The mean over the gauge transformations is a gauge-invariant wave function. -/
theorem mem_gaugeInvariantL2_of_ae {u : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hu : ∀ᵐ U ∂Measure.pi fun _ ↦ μ, u U = ((gaugeMean μ Λ f U).toReal : ℂ)) :
    u ∈ gaugeInvariantL2 μ Λ :=
  (mem_gaugeInvariantL2_iff_ae μ Λ u).2 fun k ↦ by
    filter_upwards [hu, (measurePreserving_gaugeAct μ Λ k).quasiMeasurePreserving.ae hu]
      with U h2 h3
    change u (gaugeAct (Λ := Λ) k U) = _
    rw [h3, h2, gaugeMean_gaugeAct]

/-- **The mean over the gauge transformations does not decrease the gain.** -/
theorem densityLinksGain_le_gaugeMean (hν : IsClassDensity μ ν) (hB : MeasurableSet B)
    (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Measurable f) (hNt : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    densityLinksGain μ ν Λ plaq B a b 0 0 f ≤
      densityLinksGain μ ν Λ plaq B a b 0 0 (gaugeMean μ Λ f) := by
  have hg := measurable_gaugeMean (μ := μ) (Λ := Λ) hf
  have hNg := lintegral_sq_gaugeMean (μ := μ) (Λ := Λ) hf
  have hl : ∀ e, linkDensityGain μ ν e (gaugeMean μ Λ f) ≠ ∞ := fun e ↦
    ne_top_of_le_ne_top hNt ((linkDensityGain_le μ hν e hg).trans_eq hNg)
  have hp : ∀ p, ∫⁻ U in {U | (plaq p).2.holonomy U ∈ B}, gaugeMean μ Λ f U ^ 2
      ∂(Measure.pi fun _ ↦ μ) ≠ ∞ := fun p ↦ ne_top_of_le_ne_top hNt
    ((setLIntegral_le_lintegral _ _).trans_eq hNg)
  have h3 := sum_le_sum fun e (_ : e ∈ (univ : Finset E)) ↦
    ENNReal.toReal_mono (hl e) (linkDensityGain_le_gaugeMean (Λ := Λ) hν hf e)
  have h4 := sum_le_sum fun p (_ : p ∈ (univ : Finset P)) ↦ ENNReal.toReal_mono (hp p)
    (setLIntegral_le_gaugeMean (Λ := Λ) hf (measurable_holonomy (plaq p).2 hB) fun φ W hW ↦ by
      change (plaq p).2.holonomy (gaugeAct (Λ := Λ) φ W) ∈ B at hW
      rw [GroupElement.holonomy_gaugeAct] at hW
      have h5 := hconj (φ (plaq p).1)⁻¹ _ hW
      change (plaq p).2.holonomy W ∈ B
      convert h5 using 1
      group)
  unfold densityLinksGain totalGain
  simp only [zero_mul, add_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left h3 ha) (mul_le_mul_of_nonneg_left h4 hb)

/-- The gain of a vertex is at most the norm. -/
theorem densityLinksGain_le_add {a b J : ℝ} (hJ : 0 ≤ J) (hf : Measurable f)
    (hNt : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    densityLinksGain μ ν Λ plaq B a b J 0 f ≤ densityLinksGain μ ν Λ plaq B a b 0 0 f +
      J * Fintype.card V * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal := by
  set N := ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) with hN
  have h4 : ∑ v, (vertexGain μ Λ v f).toReal ≤ Fintype.card V * N.toReal :=
    (sum_le_sum fun v _ ↦ ENNReal.toReal_mono hNt
      ((isAveraging_vertex μ Λ v).averageGain_le hf)).trans_eq (by simp)
  have h5 := mul_le_mul_of_nonneg_left h4 hJ
  unfold densityLinksGain totalGain
  simp only [zero_mul, add_zero]
  linarith

/-- **The lowest energy of the pure gauge theory**, over the gauge-invariant functions, is that of
all functions with any energy `J` of a charge. -/
theorem lowestDensityEnergy_invariant (hν : IsClassDensity μ ν) (hB : MeasurableSet B)
    (hconj : ∀ k, ∀ g ∈ B, k * g * k⁻¹ ∈ B) {a b J : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) :
    lowestValue (gaugeInvariantL2 μ Λ) (densityTwoFieldForm μ ν Λ plaq B a b 0 0) =
      lowestDensityEnergy μ ν Λ plaq B a b J 0 := by
  have hone : ∃ f ∈ gaugeInvariantL2 μ Λ, f ≠ 0 :=
    ⟨_, indicator_mem_gaugeInvariantL2 MeasurableSet.univ fun _ _ ↦ by simp,
      indicator_ne_zero MeasurableSet.univ (measure_ne_top _ _) (by simp)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_lowestValue hone fun f hf ↦ ?_)
  · obtain ⟨f, hf, hN0, hNt, hge⟩ := exists_densityLinksGain_ge (Λ := Λ) (plaq := plaq)
      (J := J) hν hB ha hb hJ le_rfl hε
    set N := ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) with hN
    have hg := measurable_gaugeMean (μ := μ) (Λ := Λ) hf
    have hNg : ∫⁻ U, gaugeMean μ Λ f U ^ 2 ∂(Measure.pi fun _ ↦ μ) = N := lintegral_sq_gaugeMean hf
    have hNr : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
    have h1 := lowestValue_density_mul_le (Λ := Λ) (plaq := plaq) (h := 0) (J := 0)
      (W := gaugeInvariantL2 μ Λ) (fun _ hu ↦ mem_gaugeInvariantL2_of_ae hu)
      hν hB ha hb le_rfl le_rfl hg (hNg ▸ hNt)
    rw [hNg] at h1
    have h2 := densityLinksGain_le_gaugeMean (Λ := Λ) (plaq := plaq) hν hB hconj ha hb hf hNt
    have h3 := densityLinksGain_le_add (ν := ν) (Λ := Λ) (plaq := plaq) (B := B) (a := a) (b := b)
      hJ hf hNt
    rw [← hN] at h3
    refine le_of_mul_le_mul_right ?_ hNr
    unfold totalWeight at h1 hge
    linarith
  · have h1 := lowestValue_mul_le (W := ⊤) (densityTwoFieldForm_nonneg (Λ := Λ) (plaq := plaq)
      (B := B) hν ha hb hJ le_rfl) (f := f) trivial
    refine h1.trans (le_of_eq (densityTwoFieldForm_of_gaugeInvariant hf))

end LGT.CompactGroup

end

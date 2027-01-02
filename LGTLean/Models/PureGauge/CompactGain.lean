/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.CompactMatter

/-!
# The lowest energy for a compact group from functions with values in `[0, ∞]`

Let `G` be a compact group and `H` the energy in two fields on `L²` of the links
(`LGT.CompactGroup.twoFieldForm`). For a function `f ≥ 0` of the links

`⟨f, H f⟩ = (a |E| + b |P| + J |V| + h |E|) ‖f‖² - gain f`,

where `gain f` (`LGT.CompactGroup.linksGain`) has the mean products of `f` with its transforms by
multiplications of a link and by gauge transformations at a vertex, and the integrals of `f²` over
the sets with a holonomy or a link in `B`.

* `LGT.CompactGroup.lowestEnergy_mul_le`: every function `f ≥ 0` bounds the lowest energy from
  above.
* `LGT.CompactGroup.exists_linksGain_ge`: there are functions `f ≥ 0` whose bounds are as near to
  the lowest energy as one wants.
-/

open MeasureTheory Function Finset
open scoped ENNReal

noncomputable section

namespace LGT.CompactGroup

open GroupElement (gaugeAct)

/-- The sum of the four kinds of gains with the couplings. -/
def totalGain {P V E : Type*} [Fintype P] [Fintype V] [Fintype E] (a b J h : ℝ) (l : E → ℝ≥0∞)
    (p : P → ℝ≥0∞) (v : V → ℝ≥0∞) (m : E → ℝ≥0∞) : ℝ :=
  a * ∑ e, (l e).toReal + b * ∑ q, (p q).toReal + J * ∑ x, (v x).toReal + h * ∑ e, (m e).toReal

theorem totalGain_mono {P V E : Type*} [Fintype P] [Fintype V] [Fintype E] {a b J h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l l' : E → ℝ≥0∞} {p p' : P → ℝ≥0∞}
    {v v' : V → ℝ≥0∞} {m m' : E → ℝ≥0∞} (hl : ∀ e, l e ≤ l' e) (hp : ∀ q, p q ≤ p' q)
    (hv : ∀ x, v x ≤ v' x) (hm : ∀ e, m e ≤ m' e) {N : ℝ≥0∞} (hN : N ≠ ∞) (hl' : ∀ e, l' e ≤ N)
    (hp' : ∀ q, p' q ≤ N) (hv' : ∀ x, v' x ≤ N) (hm' : ∀ e, m' e ≤ N) :
    totalGain a b J h l p v m ≤ totalGain a b J h l' p' v' m' := by
  unfold totalGain
  gcongr with e _ q _ x _ e _
  exacts [ne_top_of_le_ne_top hN (hl' e), hl e, ne_top_of_le_ne_top hN (hp' q), hp q,
    ne_top_of_le_ne_top hN (hv' x), hv x, ne_top_of_le_ne_top hN (hm' e), hm e]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] (Λ : Lattice V E)
  (plaq : P → Σ x : V, Λ.Path x x) (B : Set G)

/-- Multiplications of a link give an average. -/
theorem isAveraging_link (e : E) : IsAveraging (Measure.pi fun _ : E ↦ μ) μ
    fun (k : G) (U : E → G) ↦ Pi.mulSingle e k * U where
  preserving _ := measurePreserving_mul_left _ _
  measurable := measurable_linkAct e
  average k U F hF := by
    have h1 := (measurePreserving_mul_right μ k).lintegral_comp
      (f := fun k' ↦ F (Pi.mulSingle e k' * U))
      (hF.comp ((measurable_linkAct e).comp measurable_prodMk_right))
    refine (lintegral_congr fun k' ↦ ?_).trans h1
    rw [← mul_assoc, ← Pi.mulSingle_mul]

omit [DecidableEq E] [Fintype V] in
/-- Gauge transformations at a vertex give an average. -/
theorem isAveraging_vertex (v : V) : IsAveraging (Measure.pi fun _ : E ↦ μ) μ
    fun (k : G) (U : E → G) ↦ gaugeAct (Λ := Λ) (Pi.mulSingle v k) U where
  preserving _ := measurePreserving_gaugeAct μ Λ _
  measurable := measurable_vertexAct v
  average k U F hF := by
    have h1 := (measurePreserving_mul_right μ k).lintegral_comp
      (f := fun k' ↦ F (gaugeAct (Λ := Λ) (Pi.mulSingle v k') U))
      (hF.comp ((measurable_vertexAct v).comp measurable_prodMk_right))
    refine (lintegral_congr fun k' ↦ ?_).trans h1
    rw [GroupElement.gaugeAct_gaugeAct, ← Pi.mulSingle_mul]

/-- **The gain of a function of the links.** -/
def linksGain (a b J h : ℝ) (f : (E → G) → ℝ≥0∞) : ℝ :=
  totalGain a b J h (fun e ↦ linkGain μ e f)
    (fun p ↦ ∫⁻ U in {U | (plaq p).2.holonomy U ∈ B}, f U ^ 2 ∂Measure.pi fun _ ↦ μ)
    (fun v ↦ vertexGain μ Λ v f) fun e ↦ ∫⁻ U in {U | U e ∈ B}, f U ^ 2 ∂Measure.pi fun _ ↦ μ

/-- The sum of the couplings. -/
def totalWeight (V E P : Type*) [Fintype V] [Fintype E] [Fintype P] (a b J h : ℝ) : ℝ :=
  a * Fintype.card E + b * Fintype.card P + J * Fintype.card V + h * Fintype.card E

variable {μ Λ plaq B} {a b J h : ℝ}

omit [SecondCountableTopology G] in
/-- The energy from the projections. -/
theorem twoFieldForm_eq (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    twoFieldForm μ Λ plaq B a b J h f = totalWeight V E P a b J h * ‖f‖ ^ 2 -
      totalGain a b J h (fun e ↦ ENNReal.ofReal (‖(fluxFree μ e).starProjection f‖ ^ 2))
        (fun p ↦ ENNReal.ofReal (‖(nearlyFlat μ Λ plaq B p).starProjection f‖ ^ 2))
        (fun v ↦ ENNReal.ofReal (‖(chargeFree μ Λ v).starProjection f‖ ^ 2))
        fun e ↦ ENNReal.ofReal (‖(nearlyAligned μ B e).starProjection f‖ ^ 2) := by
  simp only [twoFieldForm, excitedForm, sq_norm_sub_projection, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, totalGain, totalWeight, ENNReal.toReal_ofReal (sq_nonneg _)]
  ring

variable {f : (E → G) → ℝ≥0∞}

/-- **A function `f ≥ 0` bounds the lowest energy from above**, also that of the functions in a
subspace that contains it. -/
theorem lowestEnergy_mul_le_of_mem {W : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))}
    (hW : ∀ u : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ),
      (∀ᵐ U ∂Measure.pi fun _ ↦ μ, u U = ((f U).toReal : ℂ)) → u ∈ W)
    (hB : MeasurableSet B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (hf : Measurable f) (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    lowestEnergy μ Λ plaq B W a b J h * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤
      totalWeight V E P a b J h * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal -
        linksGain μ Λ plaq B a b J h f := by
  set N := ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) with hNd
  have hmem := memLp_toReal hf hN.lt_top
  set u := hmem.toLp _ with hu
  have hue : ∀ᵐ U ∂Measure.pi fun _ ↦ μ, u U = ((f U).toReal : ℂ) := hmem.coeFn_toLp
  have hue' : ∀ᵐ U ∂Measure.pi fun _ ↦ μ, ‖u U‖ₑ = f U := by
    filter_upwards [hue, ae_ne_top hf hN.lt_top] with U h1 h2
    rw [h1, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal h2]
  have hun : ENNReal.ofReal (‖u‖ ^ 2) = N := by
    rw [ofReal_sq_norm_L2]
    exact lintegral_congr_ae (hue'.mono fun U h1 ↦ congrArg (· ^ 2) h1)
  have hun' : ‖u‖ ^ 2 = N.toReal := by rw [← hun, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hsup : ∀ {S : Set (E → G)}, MeasurableSet S →
      ∫⁻ U in S, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≤
        ENNReal.ofReal (‖(supportedL2 (Measure.pi fun _ ↦ μ) S).starProjection u‖ ^ 2) :=
    fun hS ↦ by
      rw [sq_norm_projection_supportedL2 hS]
      exact (lintegral_congr_ae (ae_restrict_of_ae
        (hue'.mono fun U h1 ↦ congrArg (· ^ 2) h1.symm))).le
  have hle : ∀ (K : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))) [K.HasOrthogonalProjection],
      ENNReal.ofReal (‖K.starProjection u‖ ^ 2) ≤ N := fun K _ ↦ by
    rw [← hun]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le u) 2)
  have h1 : linksGain μ Λ plaq B a b J h f ≤ _ := totalGain_mono ha hb hJ hh
    (fun e ↦ averageGain_le_sq_norm_projection (isAveraging_link μ e) hf hue hN.lt_top)
    (fun p ↦ hsup (measurable_holonomy _ hB))
    (fun v ↦ averageGain_le_sq_norm_projection (isAveraging_vertex μ Λ v) hf hue hN.lt_top)
    (fun e ↦ hsup (measurable_pi_apply e hB)) hN (fun e ↦ hle _) (fun p ↦ hle _) (fun v ↦ hle _)
    fun e ↦ hle _
  have h2 := twoFieldForm_eq (μ := μ) (Λ := Λ) (plaq := plaq) (B := B) (a := a) (b := b) (J := J)
    (h := h) u
  have h3 : lowestEnergy μ Λ plaq B W a b J h * ‖u‖ ^ 2 ≤ twoFieldForm μ Λ plaq B a b J h u :=
    lowestValue_mul_le (twoFieldForm_nonneg ha hb hJ hh) (hW u hue)
  rw [← hun']
  refine h3.trans (h2.le.trans ?_)
  exact sub_le_sub_left h1 _

/-- A function `f ≥ 0` bounds the lowest energy of all functions from above. -/
theorem lowestEnergy_mul_le (hB : MeasurableSet B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (hf : Measurable f) (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    lowestEnergy μ Λ plaq B ⊤ a b J h * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤
      totalWeight V E P a b J h * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal -
        linksGain μ Λ plaq B a b J h f :=
  lowestEnergy_mul_le_of_mem (fun _ _ ↦ trivial) hB ha hb hJ hh hf hN

/-- **Functions `f ≥ 0` come as near to the lowest energy as one wants.** -/
theorem exists_linksGain_ge (hB : MeasurableSet B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) : ∃ f : (E → G) → ℝ≥0∞, Measurable f ∧
      ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ 0 ∧ ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞ ∧
      (totalWeight V E P a b J h - lowestEnergy μ Λ plaq B ⊤ a b J h - ε) *
        (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤ linksGain μ Λ plaq B a b J h f := by
  have hne : ∃ f ∈ (⊤ : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))), f ≠ 0 :=
    ⟨_, trivial, indicator_ne_zero MeasurableSet.univ (measure_ne_top _ _) (by simp)⟩
  obtain ⟨u, -, hu, hlt⟩ := exists_lt_of_lowestValue_lt hne
    (lt_add_of_pos_right (lowestValue ⊤ (twoFieldForm μ Λ plaq B a b J h)) hε)
  have hfm : AEMeasurable (fun U ↦ ‖u U‖ₑ) (Measure.pi fun _ ↦ μ) :=
    (Lp.aestronglyMeasurable u).eNorm
  set f := hfm.mk _ with hfd
  have hf : Measurable f := hfm.measurable_mk
  have hfe : (fun U ↦ ‖u U‖ₑ) =ᵐ[Measure.pi fun _ ↦ μ] f := hfm.ae_eq_mk
  have hun : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [ofReal_sq_norm_L2]
    exact lintegral_congr_ae (hfe.mono fun U h1 ↦ congrArg (· ^ 2) h1.symm)
  have hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞ := hun ▸ ENNReal.ofReal_ne_top
  have hpos : 0 < ‖u‖ ^ 2 := by positivity
  refine ⟨f, hf, by rw [hun]; exact (ENNReal.ofReal_pos.2 hpos).ne', hN, ?_⟩
  have hsup : ∀ {S : Set (E → G)}, MeasurableSet S →
      ENNReal.ofReal (‖(supportedL2 (Measure.pi fun _ ↦ μ) S).starProjection u‖ ^ 2) ≤
        ∫⁻ U in S, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) := fun hS ↦ by
    rw [sq_norm_projection_supportedL2 hS]
    exact (lintegral_congr_ae (ae_restrict_of_ae
      (hfe.mono fun U h1 ↦ congrArg (· ^ 2) h1))).le
  have h1 : totalGain a b J h
      (fun e ↦ ENNReal.ofReal (‖(fluxFree μ e).starProjection u‖ ^ 2))
      (fun p ↦ ENNReal.ofReal (‖(nearlyFlat μ Λ plaq B p).starProjection u‖ ^ 2))
      (fun v ↦ ENNReal.ofReal (‖(chargeFree μ Λ v).starProjection u‖ ^ 2))
      (fun e ↦ ENNReal.ofReal (‖(nearlyAligned μ B e).starProjection u‖ ^ 2)) ≤
        linksGain μ Λ plaq B a b J h f := totalGain_mono ha hb hJ hh
    (fun e ↦ (sq_norm_projection_le_averageGain (isAveraging_link μ e) u).trans_eq
      (averageGain_congr (isAveraging_link μ e).preserving hfe))
    (fun p ↦ hsup (measurable_holonomy _ hB))
    (fun v ↦ (sq_norm_projection_le_averageGain (isAveraging_vertex μ Λ v) u).trans_eq
      (averageGain_congr (isAveraging_vertex μ Λ v).preserving hfe))
    (fun e ↦ hsup (measurable_pi_apply e hB)) hN
    (fun e ↦ (isAveraging_link μ e).averageGain_le hf) (fun p ↦ setLIntegral_le_lintegral _ _)
    (fun v ↦ (isAveraging_vertex μ Λ v).averageGain_le hf) fun e ↦ setLIntegral_le_lintegral _ _
  have h2 := twoFieldForm_eq (μ := μ) (Λ := Λ) (plaq := plaq) (B := B) (a := a) (b := b) (J := J)
    (h := h) u
  refine le_trans ?_ h1
  rw [h2, sub_lt_iff_lt_add, add_mul] at hlt
  rw [hun, ENNReal.toReal_ofReal hpos.le, lowestEnergy, sub_mul, sub_mul]
  linarith

end LGT.CompactGroup

end

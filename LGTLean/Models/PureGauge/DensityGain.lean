/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.ClassDensity
import LGTLean.Models.PureGauge.CompactGain
import LGTLean.Net.DensityDiagonal

/-!
# The energy in two fields with the electric energy `1 - ν*`

Let `G` be a compact group and `ν` a probability density that is invariant under conjugation and
inversion (`LGT.CompactGroup.IsClassDensity`), for instance the heat kernel `e^{-s C}` at the
identity, `C` the Casimir operator. On `L²` of the links take the energy

`a Σ_e (1 - ν*_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

(`LGT.CompactGroup.densityTwoFieldForm`), with `ν*_e` the average of the multiplications of `U_e`
with the weight `ν`, and the other terms as in `LGTLean/Models/PureGauge/CompactTwoField.lean`. For
`ν = 1` the operator `1 - ν*_e` is the projection `1 - P_e` of that file
(`LGT.CompactGroup.densityTwoFieldForm_one`).

* `LGT.CompactGroup.lowestDensityEnergy_mul_le`,
  `LGT.CompactGroup.exists_densityLinksGain_ge`: the lowest energy is that of the functions with
  values in `[0, ∞]`.
* `LGT.CompactGroup.densityGain_link_le`, `LGT.CompactGroup.densityGain_link_withMatter`: matter
  variables at the vertices do not change the gain of a link, in the sense of
  `LGTLean/Models/PureGauge/CompactMatter.lean`.
-/

open MeasureTheory Function Finset
open scoped ENNReal

noncomputable section

namespace LGT.CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {ν : G → ℝ≥0∞}

/-! ### The gain of a link -/

omit [CompactSpace G] [μ.IsMulLeftInvariant] in
theorem linkDensityGain_eq (hν : Measurable ν) (e : E) {f : (E → G) → ℝ≥0∞} (hf : Measurable f) :
    linkDensityGain μ ν e f = densityAverageGain (Measure.pi fun _ : E ↦ μ) μ ν
      (fun k U ↦ Pi.mulSingle e k * U) f := by
  have h1 : Measurable fun q : (E → G) × G ↦ f q.1 * f (Pi.mulSingle e q.2 * q.1) :=
    (hf.comp measurable_fst).mul (hf.comp ((measurable_linkAct e).comp measurable_swap))
  rw [linkDensityGain, lintegral_lintegral_swap (h1.mul (hν.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun k ↦ ?_
  have h2 : Measurable fun W : E → G ↦ f W * f (Pi.mulSingle e k * W) :=
    h1.comp measurable_prodMk_right
  simp only
  rw [lintegral_mul_const _ h2, mul_comm]

/-- The gain is at most the norm. -/
theorem linkDensityGain_le (h : IsClassDensity μ ν) (e : E) {f : (E → G) → ℝ≥0∞}
    (hf : Measurable f) : linkDensityGain μ ν e f ≤ ∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ := by
  rw [linkDensityGain_eq μ h.measurable e hf]
  exact densityAverageGain_le (fun k ↦ measurePreserving_mul_left _ _) h.lintegral h.measurable hf

variable {Λ : Lattice V E} {F : (E ⊕ V → G) → ℝ≥0∞}

/-- The gain for a link, with the integral over the gauge transformations first. -/
theorem densityGain_link' (h : IsClassDensity μ ν) (hF : Measurable F) (e : E) :
    densityGain μ (moveDensity ν) (.inl e) F =
      ∫⁻ k, ∫⁻ W, ∫⁻ φ, F (dress Λ φ W) * F (dress Λ φ (Pi.mulSingle e k * W)) * ν k
        ∂(Measure.pi fun _ ↦ μ) ∂(Measure.pi fun _ ↦ μ) ∂μ := by
  have hm : Measurable fun q : ((V → G) × (E → G)) × G ↦ F (dress Λ q.1.1 q.1.2) *
      F (dress Λ q.1.1 (Pi.mulSingle e q.2 * q.1.2)) * ν q.2 :=
    Measurable.mul (measurable_link_integrand hF e) (h.measurable.comp measurable_snd)
  refine (densityGain_link (Λ := Λ) μ h hF e).trans ?_
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun k ↦ ?_
  have hk : Measurable fun p : (V → G) × (E → G) ↦ F (dress Λ p.1 p.2) *
      F (dress Λ p.1 (Pi.mulSingle e k * p.2)) * ν k := hm.comp measurable_prodMk_right
  exact lintegral_prod_symm _ hk.aemeasurable

/-- **The gain of a link** in the unitary gauge, for functions of the links and the vertices. -/
theorem densityGain_link_le (h : IsClassDensity μ ν) (hF : Measurable F) (e : E) :
    densityGain μ (moveDensity ν) (.inl e) F ≤ linkDensityGain μ ν e (undress (Λ := Λ) μ F) := by
  have hm : ∀ W : E → G, Measurable fun φ : V → G ↦ F (dress Λ φ W) := fun W ↦
    hF.comp ((measurable_dress Λ).comp measurable_prodMk_right)
  have hu := measurable_undress (Λ := Λ) μ hF
  refine (densityGain_link' (Λ := Λ) μ h hF e).trans_le ?_
  refine le_trans ?_ (linkDensityGain_eq μ h.measurable e hu).ge
  refine lintegral_mono fun k ↦ ?_
  have h3 : ∀ W : E → G, ∫⁻ φ, F (dress Λ φ W) * F (dress Λ φ (Pi.mulSingle e k * W)) * ν k
      ∂(Measure.pi fun _ ↦ μ) ≤
        ν k * (undress (Λ := Λ) μ F W * undress (Λ := Λ) μ F (Pi.mulSingle e k * W)) := fun W ↦ by
    have h2 := lintegral_mul_le_sqrt (π := Measure.pi fun _ : V ↦ μ) (hm W).aemeasurable
      (hm (Pi.mulSingle e k * W)).aemeasurable
    have h4 : Measurable fun φ : V → G ↦
      F (dress Λ φ W) * F (dress Λ φ (Pi.mulSingle e k * W)) := (hm W).mul (hm _)
    rw [lintegral_mul_const _ h4, mul_comm]
    exact mul_le_mul_right h2 _
  refine (lintegral_mono h3).trans (le_of_eq ?_)
  have h1 : Measurable fun W : E → G ↦ Pi.mulSingle e k * W :=
    (measurePreserving_mul_left (Measure.pi fun _ : E ↦ μ) _).measurable
  exact lintegral_const_mul _ (hu.mul (hu.comp h1))

/-- **The gain of a link** for a function of the links. -/
theorem densityGain_link_withMatter (h : IsClassDensity μ ν) {f : (E → G) → ℝ≥0∞}
    (hf : Measurable f) (e : E) :
    densityGain μ (moveDensity ν) (.inl e) (withMatter Λ f) = linkDensityGain μ ν e f := by
  have h1 : Measurable fun q : (E → G) × G ↦ f q.1 * f (Pi.mulSingle e q.2 * q.1) * ν q.2 :=
    ((hf.comp measurable_fst).mul (hf.comp ((measurable_linkAct e).comp measurable_swap))).mul
      (h.measurable.comp measurable_snd)
  rw [densityGain_link' (Λ := Λ) μ h (measurable_withMatter hf), linkDensityGain]
  simp only [withMatter_dress, lintegral_const, measure_univ, mul_one]
  exact (lintegral_lintegral_swap h1.aemeasurable).symm

/-! ### The energy -/

variable (ν) (Λ) (plaq : P → Σ x : V, Λ.Path x x) (B : Set G)

/-- **The energy in two fields** of a function in `L²(G^E)`, with the electric energy `1 - ν*`. -/
def densityTwoFieldForm (a b J h : ℝ) (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) : ℝ :=
  a * ∑ e : E, densityForm (act := fun (k : G) (U : E → G) ↦ Pi.mulSingle e k * U) μ ν
      (fun _ ↦ measurePreserving_mul_left _ _) f + b * excitedForm (nearlyFlat μ Λ plaq B) f +
    (J * excitedForm (chargeFree μ Λ) f + h * excitedForm (nearlyAligned μ B) f)

/-- **The lowest energy**, the infimum over the functions of norm one. It need not be an
eigenvalue. -/
def lowestDensityEnergy (a b J h : ℝ) : ℝ :=
  lowestValue ⊤ (densityTwoFieldForm μ ν Λ plaq B a b J h)

/-- **The gain of a function of the links.** -/
def densityLinksGain (a b J h : ℝ) (f : (E → G) → ℝ≥0∞) : ℝ :=
  totalGain a b J h (fun e ↦ linkDensityGain μ ν e f)
    (fun p ↦ ∫⁻ U in {U | (plaq p).2.holonomy U ∈ B}, f U ^ 2 ∂Measure.pi fun _ ↦ μ)
    (fun v ↦ vertexGain μ Λ v f) fun e ↦ ∫⁻ U in {U | U e ∈ B}, f U ^ 2 ∂Measure.pi fun _ ↦ μ

variable {μ ν Λ plaq B} {a b J h : ℝ}

omit [SecondCountableTopology G] in
/-- The electric term and the other terms. -/
theorem densityTwoFieldForm_eq (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    densityTwoFieldForm μ ν Λ plaq B a b J h f =
      a * ∑ e : E, densityForm (act := fun (k : G) (U : E → G) ↦ Pi.mulSingle e k * U) μ ν
        (fun _ ↦ measurePreserving_mul_left _ _) f + twoFieldForm μ Λ plaq B 0 b J h f := by
  rw [densityTwoFieldForm, twoFieldForm]
  ring

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
theorem densityLinksGain_eq (f : (E → G) → ℝ≥0∞) : densityLinksGain μ ν Λ plaq B a b J h f =
    a * ∑ e, (linkDensityGain μ ν e f).toReal + linksGain μ Λ plaq B 0 b J h f := by
  rw [densityLinksGain, linksGain, totalGain, totalGain]
  ring

theorem densityTwoFieldForm_nonneg (hν : IsClassDensity μ ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    0 ≤ densityTwoFieldForm μ ν Λ plaq B a b J h f := by
  rw [densityTwoFieldForm_eq]
  exact add_nonneg (mul_nonneg ha (sum_nonneg fun e _ ↦
    densityForm_nonneg _ (measurable_linkAct e) hν.lintegral hν.measurable f))
      (twoFieldForm_nonneg le_rfl hb hJ hh f)

variable {f : (E → G) → ℝ≥0∞} {u : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}

/-- The energy of a function with values in `[0, ∞)`, for the projections. -/
theorem twoFieldForm_le_linksGain (hB : MeasurableSet B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (hf : Measurable f) (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞)
    (hue : ∀ᵐ U ∂Measure.pi fun _ ↦ μ, u U = ((f U).toReal : ℂ))
    (hue' : ∀ᵐ U ∂Measure.pi fun _ ↦ μ, ‖u U‖ₑ = f U)
    (hun : ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ) :
    twoFieldForm μ Λ plaq B a b J h u ≤
      totalWeight V E P a b J h * ‖u‖ ^ 2 - linksGain μ Λ plaq B a b J h f := by
  have hsup : ∀ {S : Set (E → G)}, MeasurableSet S →
      ∫⁻ U in S, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≤
        ENNReal.ofReal (‖(supportedL2 (Measure.pi fun _ ↦ μ) S).starProjection u‖ ^ 2) :=
    fun hS ↦ by
      rw [sq_norm_projection_supportedL2 hS]
      exact (lintegral_congr_ae (ae_restrict_of_ae
        (hue'.mono fun U h1 ↦ congrArg (· ^ 2) h1.symm))).le
  have hle : ∀ (K : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))) [K.HasOrthogonalProjection],
      ENNReal.ofReal (‖K.starProjection u‖ ^ 2) ≤ ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) :=
    fun K _ ↦ by
      rw [← hun]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le u) 2)
  rw [twoFieldForm_eq]
  exact sub_le_sub_left (totalGain_mono ha hb hJ hh
    (fun e ↦ averageGain_le_sq_norm_projection (isAveraging_link μ e) hf hue hN.lt_top)
    (fun p ↦ hsup (measurable_holonomy _ hB))
    (fun v ↦ averageGain_le_sq_norm_projection (isAveraging_vertex μ Λ v) hf hue hN.lt_top)
    (fun e ↦ hsup (measurable_pi_apply e hB)) hN (fun e ↦ hle _) (fun p ↦ hle _) (fun v ↦ hle _)
    fun e ↦ hle _) _

/-- The energy is at least that of the absolute value, for the projections. -/
theorem le_twoFieldForm_linksGain (hB : MeasurableSet B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (hf : Measurable f) (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞)
    (hfe : (fun U ↦ ‖u U‖ₑ) =ᵐ[Measure.pi fun _ ↦ μ] f) :
    totalWeight V E P a b J h * ‖u‖ ^ 2 - linksGain μ Λ plaq B a b J h f ≤
      twoFieldForm μ Λ plaq B a b J h u := by
  have hsup : ∀ {S : Set (E → G)}, MeasurableSet S →
      ENNReal.ofReal (‖(supportedL2 (Measure.pi fun _ ↦ μ) S).starProjection u‖ ^ 2) ≤
        ∫⁻ U in S, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) := fun hS ↦ by
    rw [sq_norm_projection_supportedL2 hS]
    exact (lintegral_congr_ae (ae_restrict_of_ae
      (hfe.mono fun U h1 ↦ congrArg (· ^ 2) h1))).le
  rw [twoFieldForm_eq]
  exact sub_le_sub_left (totalGain_mono ha hb hJ hh
    (fun e ↦ (sq_norm_projection_le_averageGain (isAveraging_link μ e) u).trans_eq
      (averageGain_congr (isAveraging_link μ e).preserving hfe))
    (fun p ↦ hsup (measurable_holonomy _ hB))
    (fun v ↦ (sq_norm_projection_le_averageGain (isAveraging_vertex μ Λ v) u).trans_eq
      (averageGain_congr (isAveraging_vertex μ Λ v).preserving hfe))
    (fun e ↦ hsup (measurable_pi_apply e hB)) hN
    (fun e ↦ (isAveraging_link μ e).averageGain_le hf) (fun p ↦ setLIntegral_le_lintegral _ _)
    (fun v ↦ (isAveraging_vertex μ Λ v).averageGain_le hf)
    fun e ↦ setLIntegral_le_lintegral _ _) _

/-- **For `ν = 1` the energy is that with the projections.** -/
theorem densityTwoFieldForm_one (u : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    densityTwoFieldForm μ (fun _ ↦ 1) Λ plaq B a b J h u = twoFieldForm μ Λ plaq B a b J h u := by
  rw [densityTwoFieldForm, twoFieldForm]
  congr 3
  refine sum_congr rfl fun e _ ↦ ?_
  exact densityForm_one _ (measurable_linkAct e)
    (fun k j U ↦ by rw [Pi.mulSingle_mul, mul_assoc])
    (fun U ↦ by rw [Pi.mulSingle_one, one_mul]) u

theorem lowestDensityEnergy_one :
    lowestDensityEnergy μ (fun _ ↦ 1) Λ plaq B a b J h = lowestEnergy μ Λ plaq B ⊤ a b J h :=
  congrArg _ (funext densityTwoFieldForm_one)

/-- **A function `f ≥ 0` is a wave function** whose energy is bounded by the gain of `f`, for all
sets `B` and all couplings. -/
theorem exists_densityTwoFieldForm_le_gain (hν : IsClassDensity μ ν) (hf : Measurable f)
    (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    ∃ u : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ),
      (∀ᵐ U ∂Measure.pi fun _ ↦ μ, u U = ((f U).toReal : ℂ)) ∧
      ‖u‖ ^ 2 = (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ∧
      ∀ (B : Set G) (a b J h : ℝ), MeasurableSet B → 0 ≤ a → 0 ≤ b → 0 ≤ J → 0 ≤ h →
        densityTwoFieldForm μ ν Λ plaq B a b J h u ≤
          totalWeight V E P a b J h * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal -
            densityLinksGain μ ν Λ plaq B a b J h f := by
  have hmem := memLp_toReal hf hN.lt_top
  set u := hmem.toLp _ with hu
  have hue : ∀ᵐ U ∂Measure.pi fun _ ↦ μ, u U = ((f U).toReal : ℂ) := hmem.coeFn_toLp
  have hue' : ∀ᵐ U ∂Measure.pi fun _ ↦ μ, ‖u U‖ₑ = f U := by
    filter_upwards [hue, ae_ne_top hf hN.lt_top] with U h1 h2
    rw [h1, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal h2]
  have hun : ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) := by
    rw [ofReal_sq_norm_L2]
    exact lintegral_congr_ae (hue'.mono fun U h1 ↦ congrArg (· ^ 2) h1)
  refine ⟨u, hue, by rw [← hun, ENNReal.toReal_ofReal (sq_nonneg _)],
    fun B a b J h hB ha hb hJ hh ↦ ?_⟩
  have h1 := twoFieldForm_le_linksGain (Λ := Λ) (plaq := plaq) hB le_rfl hb hJ hh hf hN hue hue' hun
  rw [← hun, ENNReal.toReal_ofReal (sq_nonneg _)]
  have h3 : ∀ e : E, densityForm (act := fun (k : G) (U : E → G) ↦ Pi.mulSingle e k * U) μ ν
      (fun _ ↦ measurePreserving_mul_left _ _) u = ‖u‖ ^ 2 - (linkDensityGain μ ν e f).toReal :=
    fun e ↦ by
      rw [linkDensityGain_eq μ hν.measurable e hf]
      exact densityForm_eq _ (measurable_linkAct e) hν.lintegral hν.measurable hf hue hN
  rw [densityTwoFieldForm_eq, densityLinksGain_eq]
  simp only [h3, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp only [totalWeight] at h1 ⊢
  linarith

/-- **The absolute value of a wave function** has a gain for which its energy is at most that of the
wave function, for all sets `B` and all couplings. -/
theorem exists_densityGain_ge_form (hν : IsClassDensity μ ν)
    (u : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    ∃ f : (E → G) → ℝ≥0∞, Measurable f ∧
      ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) = ENNReal.ofReal (‖u‖ ^ 2) ∧
      ∀ (B : Set G) (a b J h : ℝ), MeasurableSet B → 0 ≤ a → 0 ≤ b → 0 ≤ J → 0 ≤ h →
        totalWeight V E P a b J h * ‖u‖ ^ 2 - densityTwoFieldForm μ ν Λ plaq B a b J h u ≤
          densityLinksGain μ ν Λ plaq B a b J h f := by
  have hfm : AEMeasurable (fun U ↦ ‖u U‖ₑ) (Measure.pi fun _ ↦ μ) :=
    (Lp.aestronglyMeasurable u).eNorm
  set f := hfm.mk _ with hfd
  have hf : Measurable f := hfm.measurable_mk
  have hfe : (fun U ↦ ‖u U‖ₑ) =ᵐ[Measure.pi fun _ ↦ μ] f := hfm.ae_eq_mk
  have hun : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [ofReal_sq_norm_L2]
    exact lintegral_congr_ae (hfe.mono fun U h1 ↦ congrArg (· ^ 2) h1.symm)
  have hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞ := hun ▸ ENNReal.ofReal_ne_top
  refine ⟨f, hf, hun, fun B a b J h hB ha hb hJ hh ↦ ?_⟩
  have h1 := le_twoFieldForm_linksGain (Λ := Λ) (plaq := plaq) hB le_rfl hb hJ hh hf hN hfe
  have h3 : ∀ e : E, ‖u‖ ^ 2 - (linkDensityGain μ ν e f).toReal ≤
      densityForm (act := fun (k : G) (U : E → G) ↦ Pi.mulSingle e k * U) μ ν
        (fun _ ↦ measurePreserving_mul_left _ _) u := fun e ↦ by
    rw [linkDensityGain_eq μ hν.measurable e hf]
    exact le_densityForm _ (measurable_linkAct e) hν.lintegral hν.measurable u hf hfe hN
  have h4 := mul_le_mul_of_nonneg_left (sum_le_sum fun e (_ : e ∈ univ) ↦ h3 e) ha
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h4
  rw [densityTwoFieldForm_eq, densityLinksGain_eq]
  simp only [totalWeight] at h1 ⊢
  linarith

/-- **A function `f ≥ 0` bounds the lowest energy from above**, also that of the functions in a
subspace that contains it. -/
theorem lowestValue_density_mul_le {W : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))}
    (hW : ∀ u : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ),
      (∀ᵐ U ∂Measure.pi fun _ ↦ μ, u U = ((f U).toReal : ℂ)) → u ∈ W)
    (hν : IsClassDensity μ ν) (hB : MeasurableSet B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hf : Measurable f)
    (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    lowestValue W (densityTwoFieldForm μ ν Λ plaq B a b J h) *
      (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤
      totalWeight V E P a b J h * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal -
        densityLinksGain μ ν Λ plaq B a b J h f := by
  obtain ⟨u, hue, hun, H⟩ := exists_densityTwoFieldForm_le_gain (Λ := Λ) (plaq := plaq) hν hf hN
  have h3 : lowestValue W (densityTwoFieldForm μ ν Λ plaq B a b J h) * ‖u‖ ^ 2 ≤
      densityTwoFieldForm μ ν Λ plaq B a b J h u :=
    lowestValue_mul_le (densityTwoFieldForm_nonneg hν ha hb hJ hh) (hW u hue)
  rw [hun] at h3
  exact h3.trans (H B a b J h hB ha hb hJ hh)

/-- A function `f ≥ 0` bounds the lowest energy of all functions from above. -/
theorem lowestDensityEnergy_mul_le (hν : IsClassDensity μ ν) (hB : MeasurableSet B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hf : Measurable f)
    (hN : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) :
    lowestDensityEnergy μ ν Λ plaq B a b J h * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤
      totalWeight V E P a b J h * (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal -
        densityLinksGain μ ν Λ plaq B a b J h f :=
  lowestValue_density_mul_le (fun _ _ ↦ trivial) hν hB ha hb hJ hh hf hN

/-- **Functions `f ≥ 0` come as near to the lowest energy as one wants.** -/
theorem exists_densityLinksGain_ge (hν : IsClassDensity μ ν) (hB : MeasurableSet B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : (E → G) → ℝ≥0∞, Measurable f ∧
      ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ 0 ∧ ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞ ∧
      (totalWeight V E P a b J h - lowestDensityEnergy μ ν Λ plaq B a b J h - ε) *
        (∫⁻ U, f U ^ 2 ∂Measure.pi fun _ ↦ μ).toReal ≤
          densityLinksGain μ ν Λ plaq B a b J h f := by
  have hne : ∃ f ∈ (⊤ : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))), f ≠ 0 :=
    ⟨_, trivial, indicator_ne_zero MeasurableSet.univ (measure_ne_top _ _) (by simp)⟩
  obtain ⟨u, -, hu, hlt⟩ := exists_lt_of_lowestValue_lt hne
    (lt_add_of_pos_right (lowestValue ⊤ (densityTwoFieldForm μ ν Λ plaq B a b J h)) hε)
  obtain ⟨f, hf, hun, H⟩ := exists_densityGain_ge_form (Λ := Λ) (plaq := plaq) hν u
  have hpos : 0 < ‖u‖ ^ 2 := by positivity
  refine ⟨f, hf, by rw [hun]; exact (ENNReal.ofReal_pos.2 hpos).ne', hun ▸ ENNReal.ofReal_ne_top,
    le_trans ?_ (H B a b J h hB ha hb hJ hh)⟩
  rw [hun, ENNReal.toReal_ofReal hpos.le, lowestDensityEnergy]
  linarith

end LGT.CompactGroup

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GeneratorGap
import LGTLean.Net.HeatBath
import LGTLean.Net.HeatBathSymmetry
import LGTLean.Net.RealSpectrumLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Heat baths on the full complex Gibbs space

The heat bath of a region in `L²` is the orthogonal projection onto the pullback of
`L²` of the exterior marginal. On continuous real functions it agrees with the explicit
conditional integral in `ProductHeatBath`. A Poincaré bound on these functions holds with
the same constant for every complex `L²` observable, and gives a spectral gap above a
simple ground state for the sum of the single-site terms. Conversely the spectral gap
bounds the quadratic form by continuous functional calculus. Two-sided estimates thus
locate the least positive point of the spectrum, even when there is no eigenbasis.

The reference product laws can be arbitrary Borel probabilities. The element `1` is a
placeholder for forgotten coordinates in `keep`. No algebraic operations on spins are used.

This file belongs in QICLean together with the product forms and the general operator gap.
-/

noncomputable section

open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

open ContinuousLinearMap
namespace ManyBody

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {Δ : ℝ}

/-- On its full domain, a bounded operator has its usual spectrum. -/
theorem mem_spectrumSet_toPMap_iff {z : ℂ} :
    z ∈ spectrumSet (T.toPMap ⊤) ↔ z ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, ← neg_sub]
  change (¬ Function.Bijective _) ↔ _
  apply not_congr
  constructor
  · intro h
    apply IsUnit.neg
    rw [isUnit_iff_isUnit_toLinearMap, Module.End.isUnit_iff]
    exact h.comp (Submodule.topEquiv (R := ℂ) (M := H)).symm.bijective
  · intro h
    have hu := h.neg
    rw [neg_neg, isUnit_iff_isUnit_toLinearMap, Module.End.isUnit_iff] at hu
    exact hu.comp (Submodule.topEquiv (R := ℂ) (M := H)).bijective

/-- The spectral bound controls the quadratic form on the orthogonal complement
of the kernel, without assuming discrete spectrum. -/
theorem IsGappedOperator.gap_le_inner_of_bounded
    (h : IsGappedOperator (T.toPMap ⊤) 0 Δ) (hT : IsSelfAdjoint T)
    {v : H} (hv : ∀ y, T y = 0 → ⟪v, y⟫_ℂ = 0) :
    Δ * ‖v‖ ^ 2 ≤ (⟪v, T v⟫_ℂ).re := by
  let f (x : ℝ) := max (Δ - x) 0
  have hf : Continuous f := by unfold f; fun_prop
  have he : T * cfc f T = 0 := by
    calc
      _ = cfc (fun x ↦ id x * f x) T := by
        rw [cfc_mul id f T continuousOn_id hf.continuousOn, cfc_id ℝ T hT]
      _ = cfc (0 : ℝ → ℝ) T := by
        apply cfc_congr
        intro x hx
        by_cases hx' : x = 0
        · simp [hx']
        have hm := mem_spectrumSet_toPMap_iff.mpr (spectrum.algebraMap_mem ℂ hx)
        obtain ⟨t, ht, hle⟩ := h.exists_le _ hm (by simpa using hx')
        have hxt : x = t := Complex.ofReal_injective ht
        simp [f, hxt, max_eq_right (show Δ - t ≤ 0 by linarith)]
      _ = _ := cfc_zero ℝ _
  have hker : T (cfc f T v) = 0 := by
    change (T * cfc f T) v = 0
    rw [he, zero_apply]
  have hle : cfc (fun x : ℝ ↦ Δ - id x) T ≤ cfc f T :=
    (cfc_le_iff _ _ T (by fun_prop) hf.continuousOn hT).mpr fun x _ ↦ le_max_left _ _
  rw [cfc_sub (fun _ ↦ Δ) id, cfc_id ℝ T hT, cfc_const Δ T hT] at hle
  have hi := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right v
  change 0 ≤ (⟪v, _⟫_ℂ).re at hi
  rw [sub_apply, sub_apply, ContinuousLinearMap.algebraMap_apply, inner_sub_right,
    hv _ hker, inner_sub_right, ← Complex.coe_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K] at hi
  simpa [← Complex.ofReal_pow] using hi

end ManyBody

namespace LGT.HeatBath.Weight

variable {E G : Type*} [Fintype E] [TopologicalSpace G] [MeasurableSpace G]
  [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)] (W : Weight E G)

/-- The unnormalized Gibbs measure with reference law `Measure.pi μ`. -/
def gibbs : Measure (E → G) :=
  (Measure.pi μ).withDensity fun x ↦ ENNReal.ofReal (W.val x)

instance : IsFiniteMeasure (W.gibbs μ) :=
  isFiniteMeasure_withDensity_ofReal
    (W.val.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2

/-- Complex `L²` for this measure. -/
abbrev Space := Lp ℂ 2 (W.gibbs μ)

/-- Continuous real observables regarded as complex `L²` vectors. -/
def ofRealL2 : C(E → G, ℝ) →L[ℝ] W.Space μ :=
  ((ContinuousMap.toLp 2 (W.gibbs μ) ℂ).restrictScalars ℝ).comp
    (ContinuousLinearMap.compLeftContinuous ℝ (E → G) Complex.ofRealCLM)

private def complexify (f : C(E → G, ℝ)) : C(E → G, ℂ) :=
  ⟨fun x ↦ (f x : ℂ), by fun_prop⟩

private theorem ofRealL2_eq (f : C(E → G, ℝ)) :
    W.ofRealL2 μ f = ContinuousMap.toLp 2 (W.gibbs μ) ℂ (complexify f) := rfl

theorem inner_ofRealL2 (f g : C(E → G, ℝ)) :
    ⟪W.ofRealL2 μ f, W.ofRealL2 μ g⟫_ℂ = ↑(mean μ (W.val * (f * g))) := by
  rw [ofRealL2_eq, ofRealL2_eq, ContinuousMap.inner_toLp]
  change _ = Complex.ofReal (∫ x, (W.val * (f * g)) x ∂Measure.pi μ)
  rw [← integral_complex_ofReal, gibbs, integral_withDensity_eq_integral_toReal_smul
    W.val.continuous.measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [complexify, ENNReal.toReal_ofReal (W.pos x).le, Complex.real_smul, mul_comm (f x)]

theorem norm_ofRealL2_sq (f : C(E → G, ℝ)) : ‖W.ofRealL2 μ f‖ ^ 2 = W.sq μ f := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_ofRealL2]
  simp [sq, pow_two]

private theorem norm_pair (f g : C(E → G, ℝ)) :
    ‖W.ofRealL2 μ f + Complex.I • W.ofRealL2 μ g‖ ^ 2 = W.sq μ f + W.sq μ g := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, inner_smul_right, W.inner_ofRealL2 μ]
  simp [norm_ofRealL2_sq]

private theorem split_complex (f : C(E → G, ℂ)) :
    ContinuousMap.toLp 2 (W.gibbs μ) ℂ f =
      W.ofRealL2 μ ⟨fun x ↦ (f x).re, by fun_prop⟩ +
      Complex.I • W.ofRealL2 μ ⟨fun x ↦ (f x).im, by fun_prop⟩ := by
  rw [ofRealL2_eq, ofRealL2_eq, ← map_smul, ← map_add]
  congr 1
  ext x
  simp [complexify, smul_eq_mul, mul_comm Complex.I]

variable [DecidableEq E] [One G]

omit [Fintype E] [MeasurableSpace G] [CompactSpace G]
    [SecondCountableTopology G] [BorelSpace G] in
theorem continuous_keep (A : Finset E) : Continuous (keep (S := G) A) := by
  refine continuous_pi fun e ↦ ?_
  by_cases he : e ∈ A
  · simp only [keep_of_mem _ he]
    exact continuous_const
  · simp only [keep_of_notMem _ he]
    exact continuous_apply _

/-- Pull back a square-integrable function of the exterior to the full space. -/
def pullback (A : Finset E) :
    Lp ℂ 2 ((W.gibbs μ).map (keep A)) →ₗᵢ[ℂ] W.Space μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (keep A) ⟨(continuous_keep A).measurable, rfl⟩

/-- The exterior subspace includes *all* square-integrable functions of the exterior. -/
def exterior (A : Finset E) : Submodule ℂ (W.Space μ) := (W.pullback μ A).toLinearMap.range

instance (A : Finset E) : CompleteSpace (W.exterior μ A) :=
  (W.pullback μ A).isometry.isClosedEmbedding.isClosed_range.completeSpace_coe

/-- Conditional expectation given all coordinates outside `A`. -/
def projL2 (A : Finset E) : W.Space μ →L[ℂ] W.Space μ := (W.exterior μ A).starProjection

private theorem pullback_continuous (A : Finset E) (f : C(E → G, ℂ)) :
    W.pullback μ A (ContinuousMap.toLp 2 ((W.gibbs μ).map (keep A)) ℂ f) =
      ContinuousMap.toLp 2 (W.gibbs μ) ℂ (f.comp ⟨keep A, continuous_keep A⟩) := by
  rfl

theorem ofRealL2_mem {A : Finset E} {f : C(E → G, ℝ)} (hf : Off A f) :
    W.ofRealL2 μ f ∈ W.exterior μ A := by
  refine ⟨ContinuousMap.toLp 2 _ ℂ (complexify f), ?_⟩
  change W.pullback μ A _ = _
  rw [pullback_continuous, ofRealL2_eq]
  congr 1
  ext x
  have hfx : f (keep A x) = f x := hf fun _ he ↦ keep_of_notMem _ he
  simp [complexify, hfx]

variable [T2Space G]

/-- The Hilbert space projection agrees with the weighted integral on continuous functions. -/
theorem projL2_ofRealL2 (A : Finset E) (f : C(E → G, ℝ)) :
    W.projL2 μ A (W.ofRealL2 μ f) = W.ofRealL2 μ (W.proj μ A f) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (W.ofRealL2_mem μ (W.proj_off μ A f)) ?_
  rintro _ ⟨v, rfl⟩
  rw [← map_sub]
  let u := W.ofRealL2 μ (f - W.proj μ A f)
  have ho {g : C(E → G, ℝ)} (hg : Off A g) : ⟪u, W.ofRealL2 μ g⟫_ℂ = 0 := by
    unfold u
    rw [inner_ofRealL2, W.orthogonal μ f hg, Complex.ofReal_zero]
  have hd := ContinuousMap.toLp_denseRange ℂ ((W.gibbs μ).map (keep A)) ℂ (p := 2) (by simp)
  refine hd.induction_on (p := fun z ↦ ⟪u, W.pullback μ A z⟫_ℂ = 0) v
    (isClosed_eq (by fun_prop) continuous_const) fun g ↦ ?_
  rw [pullback_continuous, split_complex, inner_add_right, inner_smul_right, ho, ho,
    mul_zero, add_zero]
  all_goals
    intro x y h
    simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, keep_eq_keep_iff.mpr h]

/-- The `L²` form of a heat bath, with the unnormalized weight. -/
def energyL2 (A : Finset E) (v : W.Space μ) : ℝ := ‖v - W.projL2 μ A v‖ ^ 2

theorem energyL2_pair (A : Finset E) (f g : C(E → G, ℝ)) :
    W.energyL2 μ A (W.ofRealL2 μ f + Complex.I • W.ofRealL2 μ g) =
      W.energy μ A f + W.energy μ A g := by
  rw [energyL2, map_add, map_smul, projL2_ofRealL2, projL2_ofRealL2, add_sub_add_comm,
    ← smul_sub, ← map_sub, ← map_sub, norm_pair]
  rfl

variable {W μ} {A : Finset E} {K : ℝ}

/-- The same constant works for all complex square-integrable functions. -/
theorem Poincare.energyL2_le (h : W.Poincare μ A K) (v : W.Space μ) :
    W.energyL2 μ A v ≤ K * ∑ e ∈ A, W.energyL2 μ {e} v := by
  have hd := ContinuousMap.toLp_denseRange ℂ (W.gibbs μ) ℂ (p := 2) (by simp)
  refine hd.induction_on (p := fun z ↦ W.energyL2 μ A z ≤ K * ∑ e ∈ A, W.energyL2 μ {e} z)
    v (isClosed_le (by unfold energyL2; fun_prop) (by unfold energyL2; fun_prop)) ?_
  intro f
  rw [split_complex, energyL2_pair]
  simp_rw [energyL2_pair, sum_add_distrib, mul_add]
  exact add_le_add (h _) (h _)

/-! ### The generator on the full system -/

variable (μ W)

/-- Forgetting every coordinate leaves precisely the constants. -/
theorem exterior_univ :
    W.exterior μ univ = Submodule.span ℂ {W.ofRealL2 μ 1} := by
  apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr (W.ofRealL2_mem μ (Off.one _)))
  rintro _ ⟨v, rfl⟩
  have hd := ContinuousMap.toLp_denseRange ℂ ((W.gibbs μ).map (keep univ)) ℂ (p := 2) (by simp)
  refine hd.induction_on
    (p := fun z ↦ W.pullback μ univ z ∈ Submodule.span ℂ {W.ofRealL2 μ 1}) v
    ((Submodule.span ℂ {W.ofRealL2 μ 1}).isClosed_of_finiteDimensional.preimage
      (W.pullback μ univ).continuous) fun g ↦ ?_
  rw [pullback_continuous, ofRealL2_eq]
  refine Submodule.mem_span_singleton.mpr ⟨g 1, ?_⟩
  rw [← map_smul]
  congr 1
  ext x
  simp [complexify, keep]

omit [DecidableEq E] in
theorem ofRealL2_one_ne_zero : W.ofRealL2 μ 1 ≠ 0 := by
  classical
  intro h
  have h₁ := W.norm_ofRealL2_sq μ 1
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), sq, one_pow, mul_one] at h₁
  have h₂ : 0 < mean μ W.val := by
    have h := (W.marginal μ univ).pos 1
    change 0 < resample μ univ W.val 1 at h
    rw [resample_apply] at h
    simpa [mean] using h
  exact h₂.ne h₁

/-- The positive heat-bath operator `∑ e, (1 - Pₑ)`. The Markov generator has the
opposite sign. -/
def generatorL2 : W.Space μ →L[ℂ] W.Space μ := ∑ e : E, (1 - W.projL2 μ {e})

/-- The bottom of the positive spectrum, when nonempty. Two-sided bounds
on the Poincaré constant guarantee attainment by `Poincare.gapL2_spec`. -/
def gapL2 : ℝ := sInf {t : ℝ | 0 < t ∧ (t : ℂ) ∈ spectrum ℂ (W.generatorL2 μ)}

omit [T2Space G] [CompactSpace G] [∀ e, IsProbabilityMeasure (μ e)] in
theorem isSelfAdjoint_generatorL2 : IsSelfAdjoint (W.generatorL2 μ) :=
  isSelfAdjoint_sum _ fun _ _ ↦ (IsSelfAdjoint.one _).sub (isSelfAdjoint_starProjection _)

omit [T2Space G] in
theorem generatorL2_one : W.generatorL2 μ (W.ofRealL2 μ 1) = 0 := by
  rw [generatorL2, sum_apply]
  refine sum_eq_zero fun e _ ↦ ?_
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, projL2]
  exact (Submodule.starProjection_eq_self_iff.mpr (W.ofRealL2_mem μ (Off.one _))).symm

omit [T2Space G] [CompactSpace G] [∀ e, IsProbabilityMeasure (μ e)] in
theorem inner_generatorL2 (v : W.Space μ) :
    (⟪v, W.generatorL2 μ v⟫_ℂ).re = ∑ e, W.energyL2 μ {e} v := by
  rw [generatorL2, sum_apply, inner_sum, Complex.re_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [sub_apply, one_apply_eq_self, energyL2]
  have h : ⟪v - W.projL2 μ {e} v, W.projL2 μ {e} v⟫_ℂ = 0 :=
    (W.exterior μ {e}).starProjection_inner_eq_zero _ _
      ((W.exterior μ {e}).starProjection_apply_mem v)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (v - W.projL2 μ {e} v)]
  conv_rhs => rw [inner_sub_left, ← inner_conj_symm (W.projL2 μ {e} v), h, map_zero, sub_zero]
  rfl

private theorem exists_groundL2 : ∃ Ω : W.Space μ, ‖Ω‖ = 1 ∧
    W.exterior μ univ = Submodule.span ℂ {Ω} ∧
    (Ω, 0) ∈ ((W.generatorL2 μ).toPMap ⊤).graph := by
  let u := W.ofRealL2 μ 1
  have hu : u ≠ 0 := W.ofRealL2_one_ne_zero μ
  let Ω := (‖u‖ : ℂ)⁻¹ • u
  have hΩ : ‖Ω‖ = 1 := norm_smul_inv_norm hu
  have hm : W.exterior μ univ = Submodule.span ℂ {Ω} := by
    rw [exterior_univ, Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))))]
  refine ⟨Ω, hΩ, hm, ?_⟩
  exact (LinearPMap.mem_graph_iff _).mpr
    ⟨⟨Ω, trivial⟩, rfl, show W.generatorL2 μ Ω = 0 by
      unfold Ω u
      rw [map_smul, generatorL2_one, smul_zero]⟩

variable {μ W}

/-- The full operator on complex Gibbs `L²` has simple ground energy zero. Every other
point of its spectrum is real and at least `1/K`, including for infinite spin spaces. -/
theorem Poincare.isGappedOperator (h : W.Poincare μ univ K) (hK : 0 < K) :
    ManyBody.IsGappedOperator ((W.generatorL2 μ).toPMap ⊤) 0 K⁻¹ := by
  obtain ⟨Ω, hΩ, hm, h0⟩ := W.exists_groundL2 μ
  have hs : IsSelfAdjoint ((W.generatorL2 μ).toPMap ⊤) := by
    rw [LinearPMap.isSelfAdjoint_def,
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ (by simp)]
    have h' : (W.generatorL2 μ).adjoint = W.generatorL2 μ := W.isSelfAdjoint_generatorL2 μ
    rw [h']
  refine ManyBody.isGappedOperator_of_gap hs hΩ h0 (inv_pos.mpr hK) ?_
  intro x y hxy
  obtain ⟨v, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).mp hxy
  change _ ≤ (⟪(v : W.Space μ), W.generatorL2 μ v⟫_ℂ).re
  rw [inner_generatorL2, inv_mul_le_iff₀ hK]
  refine le_trans ?_ (h.energyL2_le v)
  have hp : W.projL2 μ univ (v : W.Space μ) = ⟪Ω, (v : W.Space μ)⟫_ℂ • Ω := by
    unfold projL2
    simp only [hm, Submodule.starProjection_unit_singleton ℂ hΩ]
  have hnorm := (W.exterior μ univ).norm_sq_eq_add_norm_sq_starProjection (v : W.Space μ)
  rw [Submodule.starProjection_orthogonal_val] at hnorm
  change ‖(v : W.Space μ)‖ ^ 2 = ‖W.projL2 μ univ v‖ ^ 2 + W.energyL2 μ univ v at hnorm
  rw [hnorm, hp, norm_smul, hΩ, mul_one, add_sub_cancel_left]

/-- The spectral bound implies the continuous Poincaré inequality with the
reciprocal constant. No assumption on the spectral type is needed. -/
theorem poincare_of_isGappedOperator {Δ : ℝ}
    (h : ManyBody.IsGappedOperator ((W.generatorL2 μ).toPMap ⊤) 0 Δ) :
    W.Poincare μ univ Δ⁻¹ := by
  intro f
  let g := f - W.proj μ univ f
  have hk (y : W.Space μ) (hy : W.generatorL2 μ y = 0) : y ∈ W.exterior μ univ := by
    obtain ⟨Ω, hΩ, hm, h0⟩ := W.exists_groundL2 μ
    rw [hm]
    exact (h.mem_graph_zero_iff hΩ h0).mp
      ((LinearPMap.mem_graph_iff _).mpr ⟨⟨y, trivial⟩, rfl, hy⟩)
  have hv (y : W.Space μ) (hy : W.generatorL2 μ y = 0) :
      ⟪W.ofRealL2 μ g, y⟫_ℂ = 0 := by
    unfold g
    rw [map_sub, ← projL2_ofRealL2]
    exact (W.exterior μ univ).starProjection_inner_eq_zero _ _ (hk y hy)
  have hi := h.gap_le_inner_of_bounded (W.isSelfAdjoint_generatorL2 μ) hv
  have ha (e : E) : W.energyL2 μ {e} (W.ofRealL2 μ g) = W.energy μ {e} f := by
    have ho := (W.proj_off μ univ f).subset (subset_univ ({e} : Finset E))
    rw [energyL2, projL2_ofRealL2, ← map_sub, norm_ofRealL2_sq]
    unfold g
    rw [map_sub, W.proj_fixed μ ho, sub_sub_sub_cancel_right]
    rfl
  rw [norm_ofRealL2_sq, inner_generatorL2] at hi
  simp_rw [ha] at hi
  rw [le_inv_mul_iff₀ h.gap_pos]
  exact hi

/-- The optimal Poincaré constant and the spectral gap are reciprocals. -/
theorem poincare_iff_isGappedOperator (hK : 0 < K) :
    W.Poincare μ univ K ↔ ManyBody.IsGappedOperator ((W.generatorL2 μ).toPMap ⊤) 0 K⁻¹ :=
  ⟨fun h ↦ h.isGappedOperator hK,
    fun h ↦ by simpa only [inv_inv] using poincare_of_isGappedOperator h⟩

/-- Two-sided estimates on the optimal Poincaré constant locate the *least*
positive point of the spectrum. It need not be an eigenvalue. -/
theorem Poincare.gapL2_spec (h : W.Poincare μ univ K) (hK : 0 < K)
    {k : ℝ} (hk : 0 < k) (hl : ∀ K', W.Poincare μ univ K' → k ≤ K') :
    IsLeast {t : ℝ | 0 < t ∧ (t : ℂ) ∈ spectrum ℂ (W.generatorL2 μ)} (W.gapL2 μ) ∧
      ManyBody.IsGappedOperator ((W.generatorL2 μ).toPMap ⊤) 0 (W.gapL2 μ) ∧
      K⁻¹ ≤ W.gapL2 μ ∧ W.gapL2 μ ≤ k⁻¹ := by
  let A := (W.generatorL2 μ).toPMap ⊤
  have hg : ManyBody.IsGappedOperator A 0 K⁻¹ := h.isGappedOperator hK
  have hne : ∃ x : ℝ, (x : ℂ) ∈ ManyBody.spectrumSet A ∧ x ≠ 0 := by
    by_contra! he
    have hg' : ManyBody.IsGappedOperator A 0 (k / 2)⁻¹ := by
      refine { hg with gap_pos := by positivity, exists_le := ?_ }
      intro z hz hn
      obtain ⟨t, rfl, -⟩ := hg.exists_le _ hz hn
      exact (hn (congrArg Complex.ofReal (he _ hz))).elim
    exact (half_lt_self hk).not_ge (hl _ ((poincare_iff_isGappedOperator (half_pos hk)).mpr hg'))
  obtain ⟨x, hx, hx₀⟩ := hne
  have hs (z : ℂ) (hz : z ∈ ManyBody.spectrumSet A) : z = 0 ∨ K⁻¹ ≤ z.re := by
    by_cases hn : z = 0
    · exact Or.inl hn
    obtain ⟨t, rfl, ht⟩ := hg.exists_le z hz (by simpa using hn)
    exact Or.inr (by simpa using ht)
  obtain ⟨Δ, hΔ, hlo, -, hmin⟩ := ManyBody.exists_least_mem_spectrumSet
    hg.isSelfAdjoint hg.gap_pos hs hx hx₀
  have hp := hg.gap_pos.trans_le hlo
  have hgap : ManyBody.IsGappedOperator A 0 Δ := by
    refine { hg with gap_pos := hp, exists_le := ?_ }
    intro z hz hn
    obtain ⟨t, rfl, -⟩ := hg.exists_le z hz hn
    exact ⟨t, rfl, by simpa using (hmin _ hz).resolve_left (by simpa using hn)⟩
  have hleast : IsLeast {t : ℝ | 0 < t ∧ (t : ℂ) ∈ spectrum ℂ (W.generatorL2 μ)} Δ := by
    refine ⟨⟨hp, ManyBody.mem_spectrumSet_toPMap_iff.mp hΔ⟩, fun t ht ↦ ?_⟩
    simpa using (hmin t (ManyBody.mem_spectrumSet_toPMap_iff.mpr ht.2)).resolve_left
      (by simpa using ht.1.ne')
  rw [gapL2, hleast.csInf_eq]
  refine ⟨hleast, hgap, hlo, ?_⟩
  simpa using one_div_le_one_div_of_le hk (hl _ (poincare_of_isGappedOperator hgap))

/-- With nontrivial spins and full support, the spectral gap is attained
in the spectrum and bounded above by the rate of a single link. -/
theorem Poincare.gapL2_spec_of_fullSupport [Nonempty E] [Nontrivial G]
    [(Measure.pi μ).IsOpenPosMeasure] (h : W.Poincare μ univ K) :
    IsLeast {t : ℝ | 0 < t ∧ (t : ℂ) ∈ spectrum ℂ (W.generatorL2 μ)} (W.gapL2 μ) ∧
      ManyBody.IsGappedOperator ((W.generatorL2 μ).toPMap ⊤) 0 (W.gapL2 μ) ∧
      K⁻¹ ≤ W.gapL2 μ ∧ W.gapL2 μ ≤ 1 := by
  have hp := zero_lt_one.trans_le (h.one_le univ_nonempty)
  simpa only [inv_one] using h.gapL2_spec hp one_pos
    (fun _ h' ↦ h'.one_le univ_nonempty)

theorem Poincare.exists_gap (h : W.Poincare μ univ K) (hK : 0 < K)
    {k : ℝ} (hk : 0 < k) (hl : ∀ K', W.Poincare μ univ K' → k ≤ K') :
    ∃ Δ : ℝ, (Δ : ℂ) ∈ spectrum ℂ (W.generatorL2 μ) ∧
      ManyBody.IsGappedOperator ((W.generatorL2 μ).toPMap ⊤) 0 Δ ∧ K⁻¹ ≤ Δ ∧ Δ ≤ k⁻¹ := by
  obtain ⟨hs, hg, hlo, hhi⟩ := h.gapL2_spec hK hk hl
  exact ⟨_, hs.1.2, hg, hlo, hhi⟩

end LGT.HeatBath.Weight

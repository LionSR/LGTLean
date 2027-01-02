/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AverageGain
import LGTLean.Net.ExcitedDensities
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.CDF

/-!
# A second low vector from a change of sign

Let `q(f) = Σ_i c_i ‖f - P_i f‖²` be an energy on `L²(X)`, `P_i` projections, and let `p : X → G` be
a variable whose law has no atoms. Then there is a set `S ⊆ G` such that `f` has half of its weight
where `p ∈ S`. Change the sign of `f` outside of this set. The result is orthogonal to `f`, and only
the terms that see the variable `p` change.

* `LGT.exists_measure_half`: **a finite measure without atoms on a standard Borel space has a set of
  half the measure.**
* `LGT.exists_half_weight`: the same for the weight of a function in `L²(X)` and a variable.
* `LGT.excitedForm_reflection_le`: the energy of the excitations after the change of sign grows at
  most by `Σ_i ‖P_i f‖²`, the sum over the terms that do not commute with it.
* `LGT.exists_plane_of_orthogonal`: two orthogonal vectors, one with an energy near the infimum,
  span a space of vectors with low energies.

The file mentions no gauge theory.
-/

open Finset MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT

/-! ### A half of a measure -/

/-- A probability measure without atoms on the line has a half-line of measure `1/2`. -/
theorem exists_Iic_half (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ x, ν.real (Set.Iic x) = 1 / 2 := by
  set F := ProbabilityTheory.cdf ν with hF
  have hc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ by
    have h1 := F.measure_singleton x
    rw [hF, ProbabilityTheory.measure_cdf, measure_singleton] at h1
    have h2 := ENNReal.ofReal_eq_zero.1 h1.symm
    rw [F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq]
    exact le_antisymm (F.mono.leftLim_le le_rfl) (by linarith)
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc
    (((ProbabilityTheory.tendsto_cdf_atBot ν).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2)).exists)
    (((ProbabilityTheory.tendsto_cdf_atTop ν).eventually_const_le
      (by norm_num : (1 / 2 : ℝ) < 1)).exists)
  exact ⟨x, by rw [← ProbabilityTheory.cdf_eq_real]; exact hx⟩

/-- **A finite measure without atoms has a set of half the measure.** -/
theorem exists_measure_half {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y)
    [IsFiniteMeasure ν] (h : ∀ y, ν {y} = 0) :
    ∃ S, MeasurableSet S ∧ 2 * ν.real S = ν.real Set.univ := by
  by_cases h0 : ν = 0
  · exact ⟨∅, MeasurableSet.empty, by simp [h0]⟩
  have hu : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 h0
  have hj := measurableEmbedding_embeddingReal Y
  set ν' : Measure ℝ := ((ν Set.univ)⁻¹ • ν).map (embeddingReal Y) with hν'
  have hp : IsProbabilityMeasure ((ν Set.univ)⁻¹ • ν) :=
    ⟨by simp [ENNReal.inv_mul_cancel hu (measure_ne_top _ _)]⟩
  have : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hj.measurable.aemeasurable).2 hp
  have : NullSingletonClass ν' := ⟨fun x ↦ by
    rw [hν', hj.map_apply, smul_apply, smul_eq_mul]
    have h1 : (embeddingReal Y ⁻¹' {x}).Subsingleton := fun a ha b hb ↦
      hj.injective (ha.trans hb.symm)
    rcases h1.eq_empty_or_singleton with h2 | ⟨y, h2⟩
    · rw [h2, measure_empty, mul_zero]
    · rw [h2, h, mul_zero]⟩
  obtain ⟨x, hx⟩ := exists_Iic_half ν'
  refine ⟨embeddingReal Y ⁻¹' Set.Iic x, hj.measurable measurableSet_Iic, ?_⟩
  have hu' : ν.real Set.univ ≠ 0 := (ENNReal.toReal_pos hu (measure_ne_top _ _)).ne'
  rw [measureReal_def, hν', hj.map_apply, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv] at hx
  change (ν.real Set.univ)⁻¹ * ν.real _ = _ at hx
  rw [inv_mul_eq_div, div_eq_iff hu'] at hx
  linarith

/-- **A variable without atoms divides a function into two halves.** -/
theorem exists_half_weight {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {π : Measure X} {μ : Measure Y} {p : X → Y}
    (hp : MeasurePreserving p π μ) (hμ : ∀ y, μ {y} = 0) (f : Lp ℂ 2 π) :
    ∃ S, MeasurableSet S ∧
      2 * ‖(supportedL2 π (p ⁻¹' S)).starProjection f‖ ^ 2 = ‖f‖ ^ 2 := by
  set ρ : Measure X := π.withDensity fun x ↦ ‖f x‖ₑ ^ 2 with hρ
  have h1 := ofReal_sq_norm_L2 f
  have hfin : IsFiniteMeasure ρ := ⟨by
    rw [hρ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← h1]
    exact ENNReal.ofReal_lt_top⟩
  have hρp : ∀ S, MeasurableSet S → (ρ.map p).real S =
      ‖(supportedL2 π (p ⁻¹' S)).starProjection f‖ ^ 2 := fun S hS ↦ by
    rw [measureReal_def, Measure.map_apply hp.measurable hS, hρ,
      withDensity_apply _ (hp.measurable hS), ← sq_norm_projection_supportedL2 (hp.measurable hS),
      ENNReal.toReal_ofReal (sq_nonneg _)]
  obtain ⟨S, hS, h2⟩ := exists_measure_half (ρ.map p) fun y ↦ by
    have h3 := hp.measurable (measurableSet_singleton y)
    rw [Measure.map_apply hp.measurable (measurableSet_singleton y)]
    refine withDensity_absolutelyContinuous π _ ?_
    rw [hp.measure_preimage (measurableSet_singleton y).nullMeasurableSet, hμ]
  refine ⟨S, hS, ?_⟩
  rw [← hρp S hS, h2, measureReal_def, Measure.map_apply hp.measurable MeasurableSet.univ,
    Set.preimage_univ, hρ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← h1,
    ENNReal.toReal_ofReal (sq_nonneg _)]

/-! ### The change of sign -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `f` has half of its weight in `M`, the change of sign outside of `M` gives an orthogonal
vector. -/
theorem inner_reflection_eq_zero {M : Submodule ℂ H} [M.HasOrthogonalProjection] {f : H}
    (h : 2 * ‖M.starProjection f‖ ^ 2 = ‖f‖ ^ 2) : ⟪f, M.reflection f⟫_ℂ = 0 := by
  have h1 : ⟪f, M.starProjection f⟫_ℂ = ((‖M.starProjection f‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← M.starProjection_eq_self_iff.2 (M.starProjection_apply_mem f)]
    rw [← Submodule.inner_starProjection_left_eq_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [Submodule.reflection_apply, inner_sub_right, two_smul, inner_add_right, h1,
    inner_self_eq_norm_sq_to_K]
  have h2 : (((2 * ‖M.starProjection f‖ ^ 2 : ℝ)) : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by rw [h]
  push_cast at h2 ⊢
  rw [← two_mul, h2]
  exact sub_self _

variable {ι : Type*} [Fintype ι] {K : ι → Submodule ℂ H} [∀ i, (K i).HasOrthogonalProjection]

/-- A reflection that preserves a subspace commutes with the projection on it. -/
theorem norm_sub_projection_reflection {N M : Submodule ℂ H} [N.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] (h : ∀ x ∈ N, M.starProjection x ∈ N) (f : H) :
    ‖M.reflection f - N.starProjection (M.reflection f)‖ = ‖f - N.starProjection f‖ := by
  have hm : ∀ x ∈ N, M.reflection x ∈ N := fun x hx ↦ by
    rw [Submodule.reflection_apply, two_smul]
    exact sub_mem (add_mem (h x hx) (h x hx)) hx
  have h1 : N.starProjection (M.reflection f) = M.reflection (N.starProjection f) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hm _ (N.starProjection_apply_mem f)) fun w hw ↦ ?_
    rw [← map_sub, ← M.reflection_reflection w, LinearIsometryEquiv.inner_map_map]
    exact N.starProjection_inner_eq_zero f _ (hm w hw)
  rw [h1, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **The energy after the change of sign.** -/
theorem excitedForm_reflection_le {M : Submodule ℂ H} [M.HasOrthogonalProjection] {T : Finset ι}
    (h : ∀ i ∉ T, ∀ x ∈ K i, M.starProjection x ∈ K i) (f : H) :
    excitedForm K (M.reflection f) ≤
      excitedForm K f + ∑ i ∈ T, ‖(K i).starProjection f‖ ^ 2 := by
  classical
  have h1 : ∑ i ∈ T, ‖(K i).starProjection f‖ ^ 2 =
      ∑ i, if i ∈ T then ‖(K i).starProjection f‖ ^ 2 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [h1, excitedForm, excitedForm, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · rw [sq_norm_sub_projection, sq_norm_sub_projection, LinearIsometryEquiv.norm_map]
    linarith [sq_nonneg ‖(K i).starProjection (M.reflection f)‖]
  · rw [norm_sub_projection_reflection (h i hi), add_zero]

/-- The operator of the energy of the excitations. -/
def excitedOp (K : ι → Submodule ℂ H) [∀ i, (K i).HasOrthogonalProjection] : H →L[ℂ] H :=
  ∑ i, (1 - (K i).starProjection)

theorem re_inner_excitedOp (f : H) : (⟪f, excitedOp K f⟫_ℂ).re = excitedForm K f := by
  rw [excitedOp, _root_.sum_apply, inner_sum, Complex.re_sum, excitedForm]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 : ⟪f, (K i).starProjection f⟫_ℂ = ((‖(K i).starProjection f‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← (K i).starProjection_eq_self_iff.2 ((K i).starProjection_apply_mem f)]
    rw [← Submodule.inner_starProjection_left_eq_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  change (⟪f, f - (K i).starProjection f⟫_ℂ).re = _
  rw [inner_sub_right, h1, inner_self_eq_norm_sq_to_K, sq_norm_sub_projection]
  norm_cast

theorem isSymmetric_excitedOp : (excitedOp K : H →ₗ[ℂ] H).IsSymmetric := fun f g ↦ by
  change ⟪excitedOp K f, g⟫_ℂ = ⟪f, excitedOp K g⟫_ℂ
  rw [excitedOp, _root_.sum_apply, _root_.sum_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  change ⟪f - (K i).starProjection f, g⟫_ℂ = ⟪f, g - (K i).starProjection g⟫_ℂ
  rw [inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right]

/-- **Unit vectors near the lowest value** of the quadratic form of an operator exist. -/
theorem exists_unit_le_lowestValue_add {T : H →L[ℂ] H} {q : H → ℝ}
    (hq : ∀ f, (⟪f, T f⟫_ℂ).re = q f) {W : Submodule ℂ H} (hW : ∃ f ∈ W, f ≠ 0) {η : ℝ}
    (hη : 0 < η) : ∃ f ∈ W, ‖f‖ = 1 ∧ q f ≤ lowestValue W q + η := by
  obtain ⟨f, hfW, hf, h1⟩ := exists_lt_of_lowestValue_lt hW
    (lt_add_of_pos_right (lowestValue W q) hη)
  have hn : 0 < ‖f‖ := norm_pos_iff.2 hf
  refine ⟨((‖f‖⁻¹ : ℝ) : ℂ) • f, W.smul_mem _ hfW, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [← hq, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hq, ← mul_assoc, ← mul_inv,
      inv_mul_le_iff₀ (by positivity), ← sq, mul_comm]
    exact h1.le

/-- **Nearly lowest vectors are nearly eigenvectors**: let the symmetric operator `T` have a
quadratic form between `E` and `C`, with `E ≥ 0`. Then `‖T f - E f‖² ≤ C (⟨f, T f⟩ - E ‖f‖²)`. -/
theorem norm_sub_smul_sq_le {T : H →L[ℂ] H} (hT : (T : H →ₗ[ℂ] H).IsSymmetric) {E C : ℝ}
    (hE0 : 0 ≤ E) (hC0 : 0 < C) (hE : ∀ x, E * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re)
    (hC : ∀ x, (⟪x, T x⟫_ℂ).re ≤ C * ‖x‖ ^ 2) (f : H) :
    ‖T f - (E : ℂ) • f‖ ^ 2 ≤ C * ((⟪f, T f⟫_ℂ).re - E * ‖f‖ ^ 2) := by
  set y := T f - (E : ℂ) • f with hy
  have hn : ∀ x : H, ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 := hE (f - ((C⁻¹ : ℝ) : ℂ) • y)
  have h2 := hC y
  have h3 : (⟪f, T y⟫_ℂ).re = (⟪T f, y⟫_ℂ).re := by
    have h4 : ⟪T f, y⟫_ℂ = ⟪f, T y⟫_ℂ := hT f y
    rw [h4]
  have h4 : (⟪y, T f⟫_ℂ).re = (⟪T f, y⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h5 : (⟪y, f⟫_ℂ).re = (⟪f, y⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  have h6 : ‖y‖ ^ 2 = (⟪T f, y⟫_ℂ).re - E * (⟪f, y⟫_ℂ).re := by
    rw [hn]
    conv_lhs => rw [hy, inner_sub_left, inner_smul_left]
    rw [Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul]
  simp only [hn, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, h3, h4, h5] at h1
  rw [← hn f, ← hn y] at h1
  have h7 : C⁻¹ * ((⟪y, T y⟫_ℂ).re) ≤ ‖y‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hC0]
    exact h2
  have h8 := mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 hC0.le)
  have h9 : 0 ≤ C⁻¹ * (C⁻¹ * (E * ‖y‖ ^ 2)) := by positivity
  have h10 : C⁻¹ * ‖y‖ ^ 2 ≤ (⟪f, T f⟫_ℂ).re - E * ‖f‖ ^ 2 := by
    have h11 : C⁻¹ * ‖y‖ ^ 2 = C⁻¹ * (⟪T f, y⟫_ℂ).re - C⁻¹ * (E * (⟪f, y⟫_ℂ).re) := by
      rw [h6, mul_sub]
    linarith
  rwa [inv_mul_le_iff₀ hC0] at h10

/-! ### Changes of sign of functions -/

section Functions

variable {κ X : Type*} [MeasurableSpace X] {π : Measure X} {S S' : Set X}

/-- The multiplication by an indicator preserves the functions with support in a set. -/
theorem starProjection_mem_supportedL2 (hS : MeasurableSet S) (hS' : MeasurableSet S')
    {f : Lp ℂ 2 π} (hf : f ∈ supportedL2 π S') :
    (supportedL2 π S).starProjection f ∈ supportedL2 π S' := by
  refine (mem_supportedL2_iff hS').2 ?_
  filter_upwards [coeFn_starProjection_supportedL2 hS f, (mem_supportedL2_iff hS').1 hf]
    with x h1 h2 h3
  rw [h1]
  by_cases h4 : x ∈ S
  · rw [Set.indicator_of_mem h4, h2 h3]
  · rw [Set.indicator_of_notMem h4]

/-- The multiplication by the indicator of an invariant set preserves the invariant functions. -/
theorem starProjection_mem_invariantL2 {act : κ → X → X} (hact : ∀ k, MeasurePreserving (act k) π π)
    (hS : MeasurableSet S) (h : ∀ k x, act k x ∈ S ↔ x ∈ S) {f : Lp ℂ 2 π}
    (hf : f ∈ invariantL2 hact) : (supportedL2 π S).starProjection f ∈ invariantL2 hact := by
  refine mem_invariantL2_iff.2 fun k ↦ ?_
  have h1 := coeFn_starProjection_supportedL2 hS f
  filter_upwards [h1, (hact k).quasiMeasurePreserving.ae h1, mem_invariantL2_iff.1 hf k]
    with x hx hx' hx''
  rw [Function.comp_apply, hx, hx']
  by_cases h4 : x ∈ S
  · rw [Set.indicator_of_mem h4, Set.indicator_of_mem ((h k x).2 h4)]
    exact hx''
  · rw [Set.indicator_of_notMem h4, Set.indicator_of_notMem fun h' ↦ h4 ((h k x).1 h')]

end Functions

/-! ### Two low vectors -/

/-- **Two orthogonal low vectors span a space of low vectors.** Let `E` be a lower bound of the
quadratic form of `T`. -/
theorem exists_plane_of_orthogonal {T : H →ₗ[ℂ] H} {E B δ : ℝ}
    (hE : ∀ x, E * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ η > 0, ∀ f g : H, ‖f‖ = 1 → ‖g‖ = 1 → ⟪f, g⟫_ℂ = 0 → (⟪f, T f⟫_ℂ).re ≤ E + η →
      (⟪g, T g⟫_ℂ).re ≤ E + B + η → ∃ W : Submodule ℂ H, Module.finrank ℂ W = 2 ∧
        ∀ x ∈ W, (⟪x, T x⟫_ℂ).re ≤ (E + B + δ) * ‖x‖ ^ 2 := by
  set s : ℝ := √(2 * (B + 1) / δ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * (B + 1) / δ := Real.sq_sqrt (by positivity)
  have hsi : (s⁻¹) ^ 2 * (B + 1) = δ / 2 := by
    rw [inv_pow, hs2]
    field_simp
  refine ⟨min 1 (δ / (2 * (1 + s ^ 2))), lt_min one_pos (by positivity),
    fun f g hf hg hfg h1 h2 ↦ ?_⟩
  set η := min 1 (δ / (2 * (1 + s ^ 2))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : (1 + s ^ 2) * η ≤ δ / 2 := by
    have h3 := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (δ / (2 * (1 + s ^ 2))))
    linarith
  have hη3 : η ≤ δ / 2 := by nlinarith [sq_nonneg s]
  set Q : H → ℝ := fun x ↦ (⟪x, T x⟫_ℂ).re - E * ‖x‖ ^ 2 with hQ
  have hQ0 : ∀ x, 0 ≤ Q x := fun x ↦ sub_nonneg.2 (hE x)
  have hnorm : ∀ x : H, ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hQs : ∀ (c : ℂ) x, Q (c • x) = ‖c‖ ^ 2 * Q x := fun c x ↦ by
    simp only [hQ]
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', norm_smul,
      mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    ring
  -- the mixed terms
  have hmix : ∀ u v : H, Q (u + v) ≤ (1 + s ^ 2) * Q u + (1 + (s⁻¹) ^ 2) * Q v := fun u v ↦ by
    have h3 := hQ0 ((s : ℂ) • u - ((s⁻¹ : ℝ) : ℂ) • v)
    have h4 : Q ((s : ℂ) • u - ((s⁻¹ : ℝ) : ℂ) • v) + Q (u + v) =
        (1 + s ^ 2) * Q u + (1 + (s⁻¹) ^ 2) * Q v := by
      simp only [hQ, hnorm, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
      have h5 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
      linear_combination (E * ((⟪u, v⟫_ℂ).re + (⟪v, u⟫_ℂ).re) - (⟪u, T v⟫_ℂ).re -
        (⟪v, T u⟫_ℂ).re) * h5
    linarith
  have hQf : Q f ≤ η := by simp only [hQ, hf]; linarith
  have hQg : Q g ≤ B + η := by simp only [hQ, hg]; linarith
  have hgf : ⟪g, f⟫_ℂ = 0 := inner_eq_zero_symm.1 hfg
  have hind : LinearIndependent ℂ ![f, g] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun i ↦ ?_) fun i j hij ↦ ?_
    · fin_cases i
      exacts [norm_ne_zero_iff.1 (hf ▸ one_ne_zero), norm_ne_zero_iff.1 (hg ▸ one_ne_zero)]
    · fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, hfg, hgf, (hij rfl).elim]
  refine ⟨Submodule.span ℂ (Set.range ![f, g]), by simpa using finrank_span_eq_card hind,
    fun x hx ↦ ?_⟩
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at hx
  obtain ⟨c, e, rfl⟩ := Submodule.mem_span_pair.1 hx
  have h3 : ‖c • f + e • g‖ ^ 2 = ‖c‖ ^ 2 + ‖e‖ ^ 2 := by
    rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, hfg, norm_smul, norm_smul, hf, hg]
    simp
  have h4 := hmix (c • f) (e • g)
  rw [hQs, hQs] at h4
  have h5 : Q (c • f + e • g) ≤ (B + δ) * (‖c‖ ^ 2 + ‖e‖ ^ 2) := by
    refine h4.trans ?_
    have h6 : (1 + s ^ 2) * (‖c‖ ^ 2 * Q f) ≤ ‖c‖ ^ 2 * (B + δ) := by
      have : (1 + s ^ 2) * Q f ≤ B + δ := by nlinarith [sq_nonneg s]
      nlinarith [sq_nonneg ‖c‖]
    have h7 : (1 + (s⁻¹) ^ 2) * (‖e‖ ^ 2 * Q g) ≤ ‖e‖ ^ 2 * (B + δ) := by
      have : (1 + (s⁻¹) ^ 2) * Q g ≤ B + δ := by
        have h8 : (s⁻¹) ^ 2 * Q g ≤ (s⁻¹) ^ 2 * (B + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        linarith
      nlinarith [sq_nonneg ‖e‖]
    linarith
  rw [← h3] at h5
  simp only [hQ] at h5
  linarith

end LGT

end

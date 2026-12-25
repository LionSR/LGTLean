/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.StoneTheorem
import LGTLean.Net.MinMaxSpectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# An operator with a gap is bounded from below above its ground vector

Let `A` be a self-adjoint operator with the simple eigenvalue `0`, whose eigenvector is `Ω`, and
with the rest of its spectrum in `[Δ, ∞)` (`ManyBody.IsGappedOperator`). Then `Δ ‖x‖ ≤ ‖A x‖` for
all `x` in the domain that are orthogonal to `Ω` (`ManyBody.IsGappedOperator.mul_norm_le`). This is
the direction that starts from the spectrum; `ManyBody.isGappedOperator_of_gap` is the converse. No
basis of eigenvectors and no compact resolvent are assumed.

*Proof.* The operator `N = (A + i)⁻¹ (1 - |Ω⟩⟨Ω|)` is bounded and normal. A number `z ≠ 0`, `-i` is
in its spectrum only if `z⁻¹ - i` is in the spectrum of `A`, that is for `z = (t + i)⁻¹` with
`t ≥ Δ`. The number `-i` would be an isolated point of the spectrum of `N`, hence an eigenvalue, and
its eigenvector a second vector in the kernel of `A`. So `‖N‖`, the spectral radius, is at most
`(Δ² + 1)^{-1/2}`.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →ₗ.[ℂ] E} {Ω : E} {Δ : ℝ}

/-- The projection to the orthogonal complement of a unit vector. -/
private def compl (Ω : E) : E →L[ℂ] E := 1 - (innerSL ℂ Ω).smulRight Ω

omit [CompleteSpace E] in
private theorem compl_apply (w : E) : compl Ω w = w - ⟪Ω, w⟫_ℂ • Ω := rfl

omit [CompleteSpace E] in
private theorem compl_eq_self {w : E} (hw : ⟪Ω, w⟫_ℂ = 0) : compl Ω w = w := by
  rw [compl_apply, hw, zero_smul, sub_zero]

omit [CompleteSpace E] in
private theorem inner_compl (hΩ : ‖Ω‖ = 1) (w : E) : ⟪Ω, compl Ω w⟫_ℂ = 0 := by
  rw [compl_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
  simp

/-- The resolvent `(A + i μ)⁻¹` in the direction of a vector of the kernel. -/
private theorem inner_resolventI_right (hA : IsSelfAdjoint A) (h0 : (Ω, 0) ∈ A.graph) {μ : ℝ}
    (hμ : μ ≠ 0) (w : E) : (μ * Complex.I) * ⟪Ω, hA.resolventI hμ w⟫_ℂ = ⟪Ω, w⟫_ℂ := by
  have h1 := hA.mem_graph_iff_inner.mp (hA.resolventI_mem_graph hμ w) _ _ h0
  rw [inner_zero_left, inner_sub_right, inner_smul_right] at h1
  linear_combination h1

private theorem resolventI_ground (hA : IsSelfAdjoint A) (h0 : (Ω, 0) ∈ A.graph) {μ : ℝ}
    (hμ : μ ≠ 0) : (μ * Complex.I) • hA.resolventI hμ Ω = Ω := by
  have h1 := hA.resolventI_apply_add hμ h0
  rwa [zero_add, map_smul] at h1

private theorem compl_comm (hA : IsSelfAdjoint A) (h0 : (Ω, 0) ∈ A.graph) {μ : ℝ} (hμ : μ ≠ 0)
    (w : E) : compl Ω (hA.resolventI hμ w) = hA.resolventI hμ (compl Ω w) := by
  have hz : (μ * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hμ) Complex.I_ne_zero
  rw [compl_apply, compl_apply, map_sub, map_smul, ← inner_resolventI_right hA h0 hμ w,
    mul_comm, mul_smul, resolventI_ground hA h0 hμ]

omit [CompleteSpace E] in
private theorem inner_compl_left (w z : E) : ⟪compl Ω w, z⟫_ℂ = ⟪w, compl Ω z⟫_ℂ := by
  rw [compl_apply, compl_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

/-- The bounded operator `N = (A + i)⁻¹ (1 - |Ω⟩⟨Ω|)`. -/
private def cutResolvent (hA : IsSelfAdjoint A) (Ω : E) : E →L[ℂ] E :=
  hA.resolventI (one_ne_zero : (1 : ℝ) ≠ 0) ∘L compl Ω

private theorem cutResolvent_apply (hA : IsSelfAdjoint A) (w : E) :
    cutResolvent hA Ω w = hA.resolventI (one_ne_zero : (1 : ℝ) ≠ 0) (compl Ω w) := rfl

private theorem isStarNormal_cutResolvent (hA : IsSelfAdjoint A) (h0 : (Ω, 0) ∈ A.graph) :
    IsStarNormal (cutResolvent hA Ω) := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h1' : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 h1
  set R := hA.resolventI h1 with hR
  set R' := hA.resolventI h1' with hR'
  set N := cutResolvent hA Ω with hN
  have hstar : star N = R' ∘L compl Ω := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun w z ↦ ?_).symm
    change ⟪R' (compl Ω w), z⟫_ℂ = ⟪w, R (compl Ω z)⟫_ℂ
    rw [← inner_conj_symm, ← hA.inner_resolventI h1, inner_conj_symm, inner_compl_left,
      compl_comm hA h0 h1]
  refine ⟨?_⟩
  rw [hstar]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  change R' (compl Ω (R (compl Ω w))) = R (compl Ω (R' (compl Ω w)))
  rw [compl_comm hA h0 h1, compl_comm hA h0 h1']
  exact congrArg (fun F : E →L[ℂ] E ↦ F (compl Ω (compl Ω w)))
    (hA.commute_resolventI h1' h1).eq

/-- An eigenvector of `N` for a number `z ≠ 0` is one of `A` for `z⁻¹ - i`. -/
private theorem mem_graph_of_cutResolvent (hA : IsSelfAdjoint A) (hΩ : ‖Ω‖ = 1)
    (h0 : (Ω, 0) ∈ A.graph) {z : ℂ} (hz : z ≠ 0) {u : E} (hu : cutResolvent hA Ω u = z • u) :
    ⟪Ω, u⟫_ℂ = 0 ∧ (u, (z⁻¹ - Complex.I) • u) ∈ A.graph := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  set R := hA.resolventI h1 with hR
  have hRg : ∀ w, (R w, w - Complex.I • R w) ∈ A.graph := fun w ↦ by
    simpa using hA.resolventI_mem_graph h1 w
  have h2 : ⟪Ω, u⟫_ℂ = 0 := by
    have h3 : ⟪Ω, cutResolvent hA Ω u⟫_ℂ = 0 := by
      rw [cutResolvent_apply, ← compl_comm hA h0 h1, inner_compl hΩ]
    rw [hu, inner_smul_right] at h3
    exact (mul_eq_zero.1 h3).resolve_left hz
  refine ⟨h2, ?_⟩
  have h3 := A.graph.smul_mem z⁻¹ (hRg u)
  have h4 : R u = z • u := by rw [← hu, cutResolvent_apply, compl_eq_self h2]
  rw [h4, Prod.smul_mk, smul_smul, inv_mul_cancel₀ hz, one_smul] at h3
  convert h3 using 2
  rw [smul_sub, smul_smul, smul_smul, sub_smul]
  congr 2
  field_simp

/-- The spectrum of `N`. -/
private theorem mem_spectrumSet_of_cutResolvent (h : IsGappedOperator A 0 Δ) (hΩ : ‖Ω‖ = 1)
    (h0 : (Ω, 0) ∈ A.graph) {z : ℂ} (hz : z ∈ spectrum ℂ (cutResolvent h.isSelfAdjoint Ω)) :
    z = 0 ∨ z⁻¹ - Complex.I ∈ spectrumSet A := by
  have hA := h.isSelfAdjoint
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  set R := hA.resolventI h1 with hR
  set N := cutResolvent hA Ω with hN
  have hNw : ∀ w, N w = R (compl Ω w) := fun _ ↦ rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨hz0, hzA⟩ := hcon
  rw [spectrumSet, Set.mem_ofPred_eq, not_not] at hzA
  set l := z⁻¹ - Complex.I with hl
  have hl0 : l ≠ 0 := fun h' ↦ by
    have h2 := h.mem_spectrumSet
    rw [Complex.ofReal_zero, ← h'] at h2
    exact h2 hzA
  refine hz (ContinuousLinearMap.isUnit_iff_bijective.2 ⟨?_, fun w ↦ ?_⟩)
  · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    have h2 : N u = z • u := by
      have h3 : z • u - N u = 0 := by
        simpa [Algebra.algebraMap_eq_smul_one] using hu
      exact (sub_eq_zero.1 h3).symm
    obtain ⟨v, hv1, hv2⟩ := (LinearPMap.mem_graph_iff _).1
      (mem_graph_of_cutResolvent hA hΩ h0 hz0 h2).2
    have h3 : v = 0 := hzA.1 (by
      dsimp only
      rw [hv2, hv1, sub_self, LinearPMap.map_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero])
    rw [← show (v : E) = u from hv1, h3, ZeroMemClass.coe_zero]
  · obtain ⟨v, hv⟩ := hzA.2 (z⁻¹ • compl Ω w)
    have hv' : A v = z⁻¹ • compl Ω w + l • (v : E) := by
      rw [← show A v - l • (v : E) = _ from hv, sub_add_cancel]
    have hvg := A.mem_graph v
    have hvΩ : ⟪Ω, (v : E)⟫_ℂ = 0 := by
      have h2 := hA.mem_graph_iff_inner.mp hvg _ _ h0
      rw [inner_zero_left, hv', inner_add_right, inner_smul_right, inner_smul_right,
        inner_compl hΩ, mul_zero, zero_add] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left hl0
    set u₁ := A v + Complex.I • (v : E) with hu₁
    have hRu : R u₁ = v := by
      have h2 := hA.resolventI_apply_add h1 hvg
      rwa [Complex.ofReal_one, one_mul] at h2
    have hu₁Ω : ⟪Ω, u₁⟫_ℂ = 0 := by
      rw [hu₁, hv', inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_compl hΩ, hvΩ]
      simp
    have hcΩ : compl Ω Ω = 0 := by
      rw [compl_apply, inner_self_eq_norm_sq_to_K, hΩ]
      simp
    refine ⟨u₁ + (z⁻¹ * ⟪Ω, w⟫_ℂ) • Ω, ?_⟩
    have h2 : N (u₁ + (z⁻¹ * ⟪Ω, w⟫_ℂ) • Ω) = v := by
      rw [hNw, map_add, map_smul, hcΩ, smul_zero, add_zero, compl_eq_self hu₁Ω, hRu]
    have h3 : (algebraMap ℂ (E →L[ℂ] E) z - N) (u₁ + (z⁻¹ * ⟪Ω, w⟫_ℂ) • Ω) =
        z • (u₁ + (z⁻¹ * ⟪Ω, w⟫_ℂ) • Ω) - v := by
      rw [sub_apply, h2, Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h3, hu₁, hv', hl, smul_add, smul_smul, mul_inv_cancel_left₀ hz0, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hz0, one_smul, compl_apply, mul_sub,
      mul_inv_cancel₀ hz0]
    module

/-- The spectrum of `N` is in the disc of radius `(Δ² + 1)^{-1/2}`, up to the point `-i`. -/
private theorem norm_le_of_mem_spectrum_cutResolvent (h : IsGappedOperator A 0 Δ) (hΩ : ‖Ω‖ = 1)
    (h0 : (Ω, 0) ∈ A.graph) {z : ℂ} (hz : z ∈ spectrum ℂ (cutResolvent h.isSelfAdjoint Ω)) :
    z = -Complex.I ∨ ‖z‖ ^ 2 * (Δ ^ 2 + 1) ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · right; simp
  have h2 := (mem_spectrumSet_of_cutResolvent h hΩ h0 hz).resolve_left hz0
  rcases eq_or_ne (z⁻¹ - Complex.I) 0 with h3 | h3
  · left
    rw [sub_eq_zero] at h3
    rw [← inv_inv z, h3, Complex.inv_I]
  · right
    obtain ⟨t, ht, hΔt⟩ := h.exists_le _ h2 (by rwa [Complex.ofReal_zero])
    rw [zero_add] at hΔt
    have h4 : ‖z⁻¹‖ ^ 2 = t ^ 2 + 1 := by
      rw [sub_eq_iff_eq_add.1 ht, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have h5 : ‖z‖ ^ 2 * ‖z⁻¹‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, mul_inv_cancel₀ hz0, norm_one, one_pow]
    have h6 := h.gap_pos
    calc _ ≤ ‖z‖ ^ 2 * (t ^ 2 + 1) := by gcongr
      _ = 1 := by rw [← h4, h5]

/-- The point `-i` is not in the spectrum of `N`: it would be an isolated point and an
eigenvalue. -/
private theorem neg_I_notMem_spectrum_cutResolvent (h : IsGappedOperator A 0 Δ) (hΩ : ‖Ω‖ = 1)
    (h0 : (Ω, 0) ∈ A.graph) : -Complex.I ∉ spectrum ℂ (cutResolvent h.isSelfAdjoint Ω) := by
  have hA := h.isSelfAdjoint
  have hnormal := isStarNormal_cutResolvent hA h0
  set N := cutResolvent hA Ω with hN
  have hle : ∀ z ∈ spectrum ℂ N, z = -Complex.I ∨ ‖z‖ ^ 2 * (Δ ^ 2 + 1) ≤ 1 := fun _ hz ↦
    norm_le_of_mem_spectrum_cutResolvent h hΩ h0 hz
  intro hI
  classical
  set g : ℂ → ℂ := fun z ↦ if z = -Complex.I then 1 else 0 with hg
  have hgc : ContinuousOn g (spectrum ℂ N) := by
    have hcl : IsClosed {z : ℂ | ‖z‖ ^ 2 * (Δ ^ 2 + 1) ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have hnot : ∀ z : ℂ, ‖z‖ ^ 2 * (Δ ^ 2 + 1) ≤ 1 → z ≠ -Complex.I := by
      rintro _ hz rfl
      rw [norm_neg, Complex.norm_I] at hz
      have := pow_pos h.gap_pos 2
      linarith
    intro z hz
    rcases hle z hz with rfl | hz'
    · refine (continuousWithinAt_const (b := (1 : ℂ))).congr_of_eventuallyEq ?_ (by simp [hg])
      have h2 := hcl.isOpen_compl.mem_nhds (x := -Complex.I) fun hc ↦ hnot _ hc rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with w hw hw'
      simp [hg, (hle w hw').resolve_right hw]
    · refine (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq ?_
        (by simp [hg, hnot z hz'])
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (isOpen_compl_singleton.mem_nhds (hnot z hz'))] with w hw
      exact ite_eq_right hw
  have h2 : N * cfc g N = (-Complex.I) • cfc g N := by
    have e : N * cfc g N = cfc (fun z ↦ id z * g z) N := by
      rw [cfc_mul id g N, cfc_id ℂ N]
    rw [e, ← cfc_smul (-Complex.I) g N]
    refine cfc_congr fun z _ ↦ ?_
    by_cases hz : z = -Complex.I <;> simp [hg, hz]
  have h3 : cfc g N = 0 := ContinuousLinearMap.ext fun w ↦ by
    have h4 := mem_graph_of_cutResolvent hA hΩ h0 (neg_ne_zero.2 Complex.I_ne_zero)
      (congrArg (fun F : E →L[ℂ] E ↦ F w) h2 : N (cfc g N w) = (-Complex.I) • cfc g N w)
    have h5 : ((-Complex.I)⁻¹ - Complex.I) = 0 := by simp
    rw [h5, zero_smul] at h4
    obtain ⟨v, -, hv⟩ := h.exists_ground
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      ((hv _).1 (by rw [Complex.ofReal_zero, zero_smul]; exact h4.2))
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
      ((hv _).1 (by rw [Complex.ofReal_zero, zero_smul]; exact h0))
    have hb0 : b ≠ 0 := fun h' ↦ by
      rw [← hb, h', zero_smul, norm_zero] at hΩ
      exact zero_ne_one hΩ
    have h6 : cfc g N w = (a * b⁻¹) • Ω := by
      have h7 : (a * b⁻¹) • (b • v) = a • v := by rw [smul_smul, inv_mul_cancel_right₀ hb0]
      rw [hb, ha] at h7
      exact h7.symm
    have h7 : ⟪Ω, cfc g N w⟫_ℂ = 0 := h4.1
    rw [h6, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ] at h7
    have h8 : a * b⁻¹ = 0 := by simpa using h7
    rw [h6, h8, zero_smul]
    rfl
  have h4 : (1 : ℂ) ∈ spectrum ℂ (cfc g N) := by
    rw [cfc_map_spectrum g N]
    exact ⟨_, hI, by simp [hg]⟩
  rw [h3] at h4
  have hnt : Nontrivial (E →L[ℂ] E) := ⟨⟨1, 0, fun h' ↦ by
    have h5 := congrArg (fun F : E →L[ℂ] E ↦ F Ω) h'
    have h6 : Ω = 0 := h5
    rw [h6, norm_zero] at hΩ
    exact zero_ne_one hΩ⟩⟩
  rw [spectrum.zero_eq] at h4
  exact one_ne_zero h4

namespace IsGappedOperator

/-- **The gap as a bound from below**: `Δ ‖x‖ ≤ ‖A x‖` for the vectors `x` of the domain that are
orthogonal to the ground vector. -/
theorem mul_norm_le (h : IsGappedOperator A 0 Δ) (hΩ : ‖Ω‖ = 1) (h0 : (Ω, 0) ∈ A.graph) {x y : E}
    (hxy : (x, y) ∈ A.graph) (hx : ⟪Ω, x⟫_ℂ = 0) : Δ * ‖x‖ ≤ ‖y‖ := by
  have hA := h.isSelfAdjoint
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hnormal := isStarNormal_cutResolvent hA h0
  set N := cutResolvent hA Ω with hN
  -- the norm of `N`
  have hNn : ‖N‖ ^ 2 * (Δ ^ 2 + 1) ≤ 1 := by
    have h2 := IsStarNormal.spectralRadius_eq_nnNorm N
    set r : ℝ := √(Δ ^ 2 + 1)⁻¹ with hr
    have hr0 : 0 < Δ ^ 2 + 1 := by positivity
    have h3 : spectralRadius ℂ N ≤ ENNReal.ofReal r := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun z hz ↦ ?_
      have h4 := (norm_le_of_mem_spectrum_cutResolvent h hΩ h0 hz).resolve_left fun h' ↦
        neg_I_notMem_spectrum_cutResolvent h hΩ h0 (h' ▸ hz)
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
      rwa [← one_div, le_div_iff₀ hr0]
    rw [h2] at h3
    have h4 : ‖N‖ ≤ r := by
      have h5 := (ENNReal.toReal_le_toReal ENNReal.coe_ne_top ENNReal.ofReal_ne_top).2 h3
      rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.coe_toReal, coe_nnNorm] at h5
    calc ‖N‖ ^ 2 * (Δ ^ 2 + 1) ≤ r ^ 2 * (Δ ^ 2 + 1) := by gcongr
      _ = 1 := by rw [hr, Real.sq_sqrt (by positivity), inv_mul_cancel₀ hr0.ne']
  -- the conclusion
  have hy : ⟪Ω, y⟫_ℂ = 0 := by
    have h2 := hA.mem_graph_iff_inner.mp hxy _ _ h0
    rw [← h2, inner_zero_left]
  have h2 : N (y + Complex.I • x) = x := by
    rw [hN, cutResolvent_apply,
      compl_eq_self (by rw [inner_add_right, inner_smul_right, hy, hx]; simp)]
    have h3 := hA.resolventI_apply_add h1 hxy
    rwa [Complex.ofReal_one, one_mul] at h3
  have h3 : ‖y + Complex.I • x‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
    have h4 : (⟪y, Complex.I • x⟫_ℂ).re = 0 := by
      have h5 := hA.mem_graph_iff_inner.mp hxy _ _ hxy
      have h6 := congrArg Complex.im h5
      rw [← inner_conj_symm, Complex.conj_im] at h6
      rw [inner_smul_right, Complex.I_mul_re, h5]
      linarith
    rw [@norm_add_sq ℂ, norm_smul, Complex.norm_I, one_mul]
    change _ + 2 * (⟪y, Complex.I • x⟫_ℂ).re + _ = _
    rw [h4]
    ring
  have h4 : ‖x‖ ^ 2 ≤ ‖N‖ ^ 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) := by
    rw [← h3, ← mul_pow]
    have h5 := N.le_opNorm (y + Complex.I • x)
    rw [h2] at h5
    gcongr
  have hΔ := h.gap_pos
  refine le_of_sq_le_sq ?_ (norm_nonneg y)
  have h5 : ‖x‖ ^ 2 * (Δ ^ 2 + 1) ≤ ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
    calc _ ≤ ‖N‖ ^ 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) * (Δ ^ 2 + 1) := by gcongr
      _ = ‖N‖ ^ 2 * (Δ ^ 2 + 1) * (‖y‖ ^ 2 + ‖x‖ ^ 2) := by ring
      _ ≤ 1 * (‖y‖ ^ 2 + ‖x‖ ^ 2) := by gcongr
      _ = _ := one_mul _
  rw [mul_pow]
  linarith

end IsGappedOperator

end ManyBody

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FlowConvergence
import LGTLean.Net.ProductFormula.FreeStep
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import QICLean.Spectral.Filter.FilterLocality

/-!
# Filtered operators of an unbounded Hamiltonian

Let `V t = e^{-itH}` be a strongly continuous unitary group on a Hilbert space, with a self-adjoint
`H` that may be unbounded (`ManyBody.UnitaryFlow`), and let `f` be integrable. For a bounded
operator `A` the *filtered operator* is the strong integral

`Ã x = ∫ f(t) e^{itH} A e^{-itH} x dt` (`ManyBody.UnitaryFlow.filter`).

Let `f` be the kernel of QICLean whose Fourier transform is one at `0` and vanishes outside of
`(-s, s)` (`SpectralFilter.spectralKernel`).

* `ManyBody.UnitaryFlow.exists_mem_graph_filterVec`: **the filter changes the energy by at most
  `s`.** The vector `u = ∫ f(t) e^{it(H - E)} b dt` is in the domain of `H`, and
  `‖H u - E u‖ ≤ s ‖u‖`.
* `ManyBody.UnitaryFlow.filter_mem`: **if there is a gap above a space `W` of low states, `Ã` maps
  `W` to `W`.** The energies in `W` are less than `c - s`, where `c` is a lower bound of the energy
  of the vectors that are orthogonal to `W`.

* `ManyBody.UnitaryFlow.inner_filter_of_mem_graph`: the matrix elements of `Ã` between eigenvectors
  are those of `A` times the Fourier transform of `f` at the difference of the energies.

*Proof of the first statement.* For a bounded `H` this is the functional calculus: `u = g(H - E) b`,
and `|ω| |g(ω)| ≤ s |g(ω)|`. In the form `‖e^{-ihH} u - e^{-ihE} u‖ ≤ s |h| ‖u‖` it passes to the
strong limit of the unitary groups. A vector with a Lipschitz orbit is in the domain of the
generator, since the generator is self-adjoint.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology MeasureTheory SpectralFilter
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### The approximation by bounded generators -/

/-- **Every strongly continuous unitary group is the strong limit of groups with bounded
generators.** -/
theorem exists_tendsto_ofBounded (V : UnitaryFlow E) :
    ∃ (B : ℕ → E →L[ℂ] E) (hB : ∀ n, IsSelfAdjoint (B n)),
      ∀ t x, Tendsto (fun n ↦ ofBounded (B n) (hB n) t x) atTop (𝓝 (V t x)) := by
  have hA := V.isSelfAdjoint_generator
  have hm : ∀ n : ℕ, (n + 1 : ℝ) ≠ 0 := fun n ↦ by positivity
  have hlim : Tendsto (fun n : ℕ ↦ |(n + 1 : ℝ)|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hB : ∀ n, IsSelfAdjoint (hA.boundedApprox (hm n)) := fun n ↦
    hA.isSelfAdjoint_boundedApprox (hm n)
  refine ⟨fun n ↦ hA.boundedApprox (hm n), hB, fun t x ↦ ?_⟩
  refine (tendstoUniformlyOn_of_graph (K := (V.generatorGraph : Set (E × E)))
    (fun z hz ↦ subset_closure hz) (fun z hz ↦ ?_) x |t|).tendsto_at (abs_le.1 le_rfl)
  refine ⟨fun n ↦ (z.1, -Complex.I • hA.boundedApprox (hm n) z.1),
    .of_forall fun n ↦ mem_generatorGraph_ofBounded _ (hB n) z.1, ?_⟩
  have h1 := (hA.tendsto_boundedApprox hm hlim
    ((V.mem_generatorGraph_iff_generator (x := z.1) (v := z.2)).1 hz)).const_smul (-Complex.I)
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h1
  exact tendsto_const_nhds.prodMk_nhds h1

/-! ### Vectors with a Lipschitz orbit -/

/-- **A vector with a Lipschitz orbit is in the domain of the generator.** If
`‖e^{-ihH} u - e^{-ihE₁} u‖ ≤ C |h|` for all `h`, then `u` is in the domain of `H` and
`‖H u - E₁ u‖ ≤ C`. -/
theorem exists_mem_graph_of_lipschitz (V : UnitaryFlow E) {u : E} {E₁ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, ‖V t u - Complex.exp (-(t * E₁) * Complex.I) • u‖ ≤ C * |t|) :
    ∃ y, (u, y) ∈ V.generator.graph ∧ ‖y - (E₁ : ℂ) • u‖ ≤ C := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t * E₁) * Complex.I))
      (-(E₁ * Complex.I)) 0 := by
    have h1 := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (E₁ : ℂ)).neg.mul_const
      Complex.I).cexp
    simpa using h1
  have hexp0 : Complex.exp (-(((0 : ℝ) : ℂ) * E₁) * Complex.I) = 1 := by simp
  -- the bound of the form
  have h1 : ∀ x z, (x, z) ∈ V.generator.graph → ‖⟪u, z - (E₁ : ℂ) • x⟫_ℂ‖ ≤ C * ‖x‖ := by
    intro x z hx
    have hd : HasDerivAt (fun t : ℝ ↦ ⟪u, V t x - Complex.exp (-(t * E₁) * Complex.I) • x⟫_ℂ)
        ⟪u, -Complex.I • z - (-(E₁ * Complex.I)) • x⟫_ℂ 0 := by
      have h2 := (hasDerivAt_const (0 : ℝ) u).inner ℂ
        ((V.mem_generatorGraph.1 (V.mem_graph_generator.1 hx)).fun_sub (hexp.smul_const x))
      simpa only [inner_zero_left, add_zero] using h2
    have h2 := hd.le_of_lip' (C := C * ‖x‖) (by positivity) (.of_forall fun t ↦ by
      have e1 : ⟪u, V t x - Complex.exp (-(t * E₁) * Complex.I) • x⟫_ℂ =
          ⟪V (-t) u - Complex.exp (-((-t : ℝ) * E₁) * Complex.I) • u, x⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left, V.inner_apply_left, neg_neg, inner_smul_left,
          inner_smul_right, ← Complex.exp_conj]
        congr 3
        simp [Complex.conj_ofReal]
      rw [hexp0, V.map_zero, one_smul, sub_self, inner_zero_right, sub_zero, e1, sub_zero]
      refine (norm_inner_le_norm _ _).trans ?_
      have h3 := h (-t)
      rw [abs_neg] at h3
      rw [Real.norm_eq_abs]
      nlinarith [norm_nonneg x])
    have e2 : -Complex.I • z - (-(E₁ * Complex.I)) • x = -Complex.I • (z - (E₁ : ℂ) • x) := by
      module
    rwa [e2, inner_smul_right, norm_mul, norm_neg, Complex.norm_I, one_mul] at h2
  -- so `u` is in the domain of the adjoint
  have h2 : u ∈ V.generator.domain := by
    have h3 : u ∈ V.generator.adjoint.domain := by
      rw [LinearPMap.mem_adjoint_domain_iff]
      refine (((innerₛₗ ℂ u).comp V.generator.toFun).mkContinuous (C + |E₁| * ‖u‖)
        fun x ↦ ?_).continuous
      have h4 := h1 _ _ (V.generator.mem_graph x)
      change ‖⟪u, V.generator x⟫_ℂ‖ ≤ _ * ‖(x : E)‖
      have h5 : ⟪u, V.generator x⟫_ℂ =
          ⟪u, V.generator x - (E₁ : ℂ) • (x : E)⟫_ℂ + E₁ * ⟪u, (x : E)⟫_ℂ := by
        rw [inner_sub_right, inner_smul_right, sub_add_cancel]
      rw [h5]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc]
      exact add_le_add h4 (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _))
    rwa [LinearPMap.isSelfAdjoint_def.1 V.isSelfAdjoint_generator] at h3
  obtain ⟨y, hy⟩ := LinearPMap.mem_domain_iff.1 h2
  refine ⟨y, hy, ?_⟩
  have h3 := ((V.mem_generatorGraph.1 (V.mem_graph_generator.1 hy)).fun_sub
    (hexp.smul_const u)).le_of_lip' hC (.of_forall fun t ↦ by
      simpa [hexp0] using h t)
  have e2 : -Complex.I • y - (-(E₁ * Complex.I)) • u = -Complex.I • (y - (E₁ : ℂ) • u) := by
    module
  rwa [e2, norm_smul, norm_neg, Complex.norm_I, one_mul] at h3

/-! ### Filtered vectors -/

/-- **The filtered vector** `∫ f(t) e^{it(H - E₁)} b dt`. -/
def filterVec (V : UnitaryFlow E) (f : ℝ → ℝ) (E₁ : ℝ) (b : E) : E :=
  ∫ t : ℝ, ((f t : ℂ) * Complex.exp (-(t * E₁) * Complex.I)) • V (-t) b

theorem norm_phase_eq_one (t E₁ : ℝ) : ‖Complex.exp (-(t * E₁) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

variable {f : ℝ → ℝ} (V : UnitaryFlow E) {E₁ : ℝ}

theorem integrable_filterVec (hf : Integrable f) (E₁ : ℝ) (b : E) :
    Integrable fun t : ℝ ↦ ((f t : ℂ) * Complex.exp (-(t * E₁) * Complex.I)) • V (-t) b := by
  refine (hf.norm.mul_const ‖b‖).mono' ?_ (.of_forall fun t ↦ ?_)
  · refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))).smul
      (((V.continuous b).comp continuous_neg).aestronglyMeasurable)
  · rw [norm_smul, norm_mul, norm_phase_eq_one, mul_one, (V (-t)).norm_map, Complex.norm_real]

/-- Bounded operators that commute with the group act on the vector. -/
theorem map_filterVec (hf : Integrable f) {T : E →L[ℂ] E} (hT : ∀ t x, T (V t x) = V t (T x))
    (b : E) : T (V.filterVec f E₁ b) = V.filterVec f E₁ (T b) := by
  rw [filterVec, ← T.integral_comp_comm (V.integrable_filterVec hf E₁ b), filterVec]
  simp only [map_smul, hT]

/-- The filtered vectors converge with the unitary groups. -/
theorem tendsto_filterVec {U : ℕ → UnitaryFlow E}
    (hU : ∀ t x, Tendsto (fun n ↦ U n t x) atTop (𝓝 (V t x))) (hf : Integrable f) (E₁ : ℝ)
    (b : E) : Tendsto (fun n ↦ (U n).filterVec f E₁ b) atTop (𝓝 (V.filterVec f E₁ b)) := by
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖ * ‖b‖)
    (fun n ↦ ((U n).integrable_filterVec hf E₁ b).aestronglyMeasurable) (hf.norm.mul_const _)
    (fun n ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ (hU (-t) b).const_smul _)
  rw [norm_smul, norm_mul, norm_phase_eq_one, mul_one, ((U n) (-t)).norm_map, Complex.norm_real]

variable {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
include hp hs

/-- **For a bounded generator the filtered vector is `g(H - E₁) b`.** -/
theorem filterVec_ofBounded {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (E₁ : ℝ) (b : E) :
    (ofBounded H hH).filterVec (spectralKernel p s) E₁ b =
      cfc (fun z : ℂ ↦ (spectralCutoff p s (z.re - E₁) : ℂ)) H b := by
  have hn : IsStarNormal H := hH.isStarNormal
  have him : ∀ z ∈ spectrum ℂ H, z = (z.re : ℂ) := fun z hz ↦ hH.mem_spectrum_eq_re hz
  set F : ℝ → ℂ → ℂ := fun t z ↦ (spectralKernel p s t : ℂ) *
    Complex.exp (-(t * E₁) * Complex.I) * Complex.exp (t * Complex.I * z) with hF
  have hk := continuous_spectralKernel hp hs
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]
    fun_prop
  have hFb : ∀ t, ∀ z ∈ spectrum ℂ H, ‖F t z‖ ≤ |spectralKernel p s t| := fun t z hz ↦ by
    have h1 : ‖Complex.exp (t * Complex.I * z)‖ = 1 := by
      rw [him z hz, show (t : ℂ) * Complex.I * (z.re : ℂ) = ((t * z.re : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [hF]
    rw [norm_mul, norm_mul, norm_phase_eq_one, h1, mul_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hint := (integrable_spectralKernel hp hs).abs
  have h1 := cfc_integral (μ := volume) F (fun t ↦ |spectralKernel p s t|) H hFc.continuousOn
    (.of_forall hFb) hint.hasFiniteIntegral hn
  have h2 : Integrable fun t ↦ cfc (F t) H :=
    integrable_cfc F (fun t ↦ |spectralKernel p s t|) H hFc.continuousOn
      (.of_forall hFb) hint.hasFiniteIntegral hn
  have h3 : ∀ t : ℝ, cfc (F t) H b = ((spectralKernel p s t : ℂ) *
      Complex.exp (-(t * E₁) * Complex.I)) • ofBounded H hH (-t) b := fun t ↦ by
    have e1 : cfc (F t) H = ((spectralKernel p s t : ℂ) *
        Complex.exp (-(t * E₁) * Complex.I)) • cfc (fun z ↦ Complex.exp (t * Complex.I * z)) H :=
      cfc_const_mul _ _ H (by fun_prop)
    have e2 : cfc (fun z ↦ Complex.exp (t * Complex.I * z)) H =
        NormedSpace.exp ((t * Complex.I : ℂ) • H) := by
      rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) (a := (t * Complex.I : ℂ) • H),
        ← cfc_comp_const_mul (t * Complex.I : ℂ) NormedSpace.exp H (by fun_prop)]
      simp only [Complex.exp_eq_exp_ℂ]
    rw [e1, e2, ofBounded_apply, smul_apply]
    congr 4
    push_cast
    ring
  have h4 : cfc (fun z : ℂ ↦ (spectralCutoff p s (z.re - E₁) : ℂ)) H =
      cfc (fun z ↦ ∫ t, F t z) H := by
    refine cfc_congr fun z hz ↦ ?_
    rw [← integral_spectralKernel_mul_exp hp hs]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [hF]
    rw [mul_assoc (spectralKernel p s t : ℂ), ← Complex.exp_add]
    congr 2
    conv_rhs => rw [him z hz]
    push_cast
    ring
  rw [h4, h1, filterVec]
  have h5 := (ContinuousLinearMap.apply ℂ E b).integral_comp_comm h2
  simp only [ContinuousLinearMap.apply_apply] at h5
  rw [← h5]
  exact integral_congr_ae (.of_forall fun t ↦ (h3 t).symm)

/-- **The filter changes the energy by at most `s`**, for a bounded Hamiltonian. -/
theorem norm_sub_filterVec_ofBounded_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (E₁ : ℝ) (b : E) :
    ‖H ((ofBounded H hH).filterVec (spectralKernel p s) E₁ b) -
        (E₁ : ℂ) • (ofBounded H hH).filterVec (spectralKernel p s) E₁ b‖ ≤
      s * ‖(ofBounded H hH).filterVec (spectralKernel p s) E₁ b‖ := by
  have hn : IsStarNormal H := hH.isStarNormal
  have him : ∀ z ∈ spectrum ℂ H, z = (z.re : ℂ) := fun z hz ↦ hH.mem_spectrum_eq_re hz
  have hg := continuous_spectralCutoff hp hs
  set g : ℂ → ℂ := fun z ↦ (spectralCutoff p s (z.re - E₁) : ℂ)
  have hgc : Continuous g := by fun_prop
  set c : ℂ → ℂ := fun z ↦ ((max (-s) (min s (z.re - E₁)) : ℝ) : ℂ)
  have hcc : Continuous c := by fun_prop
  rw [filterVec_ofBounded hp hs hH]
  have h1 : (H - (E₁ : ℂ) • 1) * cfc g H = cfc c H * cfc g H := by
    have e1 : H - (E₁ : ℂ) • 1 = cfc (fun z : ℂ ↦ z - E₁) H := by
      rw [cfc_sub (fun z : ℂ ↦ z) (fun _ ↦ (E₁ : ℂ)) H, cfc_id' ℂ H, cfc_const _ H,
        Algebra.algebraMap_eq_smul_one]
    rw [e1, ← cfc_mul _ _ H (by fun_prop) hgc.continuousOn,
      ← cfc_mul _ _ H hcc.continuousOn hgc.continuousOn]
    refine cfc_congr fun z hz ↦ ?_
    change (z - E₁) * g z = c z * g z
    by_cases h2 : s ≤ |z.re - E₁|
    · simp only [g, spectralCutoff_eq_zero_of_le_abs p h2, Complex.ofReal_zero, mul_zero]
    · have h3 := abs_lt.1 (not_le.1 h2)
      have h4 : c z = z - E₁ := by
        simp only [c]
        rw [min_eq_right h3.2.le, max_eq_right h3.1.le]
        conv_rhs => rw [him z hz]
        push_cast
        ring
      rw [h4]
  have h2 : ‖cfc c H‖ ≤ s := norm_cfc_le hs.le fun z _ ↦ by
    simp only [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have h3 := DFunLike.congr_fun h1 b
  change H (cfc g H b) - (E₁ : ℂ) • cfc g H b = cfc c H (cfc g H b) at h3
  rw [h3]
  exact (cfc c H).le_of_opNorm_le h2 _

/-- **The filter changes the energy by at most `s`.** For every strongly continuous unitary group
`e^{-itH}` the vector `u = ∫ f(t) e^{it(H - E₁)} b dt` is in the domain of `H`, and
`‖H u - E₁ u‖ ≤ s ‖u‖`. -/
theorem exists_mem_graph_filterVec (E₁ : ℝ) (b : E) :
    ∃ y, (V.filterVec (spectralKernel p s) E₁ b, y) ∈ V.generator.graph ∧
      ‖y - (E₁ : ℂ) • V.filterVec (spectralKernel p s) E₁ b‖ ≤
        s * ‖V.filterVec (spectralKernel p s) E₁ b‖ := by
  obtain ⟨B, hB, hlim⟩ := V.exists_tendsto_ofBounded
  refine V.exists_mem_graph_of_lipschitz (by positivity) fun t ↦ ?_
  set u : ℕ → E := fun n ↦ (ofBounded (B n) (hB n)).filterVec (spectralKernel p s) E₁ b with hu
  have hulim := V.tendsto_filterVec hlim (integrable_spectralKernel hp hs) E₁ b
  refine le_of_tendsto_of_tendsto ((tendsto_isometry_apply (hlim t) hulim).sub
    (hulim.const_smul _)).norm ((hulim.norm.const_mul s).mul_const |t|) (.of_forall fun n ↦ ?_)
  change ‖ofBounded (B n) (hB n) t (u n) - Complex.exp (-(t * E₁) * Complex.I) • u n‖ ≤
    s * ‖u n‖ * |t|
  -- the curve `e^{ihE₁} e^{-ihB} u`
  have hexp : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp ((t * E₁) * Complex.I))
      (Complex.exp ((r * E₁) * Complex.I) * (E₁ * Complex.I)) r := fun r ↦ by
    have h1 := (((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (E₁ : ℂ)).mul_const
      Complex.I).cexp
    simpa using h1
  have hd : ∀ r : ℝ, HasDerivAt
      (fun t : ℝ ↦ Complex.exp ((t * E₁) * Complex.I) • ofBounded (B n) (hB n) t (u n))
      (Complex.exp ((r * E₁) * Complex.I) • ofBounded (B n) (hB n) r
        (-Complex.I • (B n (u n) - (E₁ : ℂ) • u n))) r := fun r ↦ by
    refine ((hexp r).smul (hasDerivAt_of_mem (mem_generatorGraph_ofBounded (B n) (hB n) (u n))
      r)).congr_deriv ?_
    simp only [map_smul, map_sub]
    module
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := s * ‖u n‖)
    (fun r _ ↦ (hd r).hasDerivWithinAt) (fun r _ ↦ ?_) convex_univ (Set.mem_univ 0)
    (Set.mem_univ t)
  · have h2 : ‖ofBounded (B n) (hB n) t (u n) - Complex.exp (-(t * E₁) * Complex.I) • u n‖ =
        ‖Complex.exp ((t * E₁) * Complex.I) • (ofBounded (B n) (hB n) t (u n) -
          Complex.exp (-(t * E₁) * Complex.I) • u n)‖ := by
      have h3 := norm_phase_eq_one (-t) E₁
      rw [norm_smul, show ((t : ℂ) * E₁) * Complex.I = -((-t : ℝ) * E₁) * Complex.I by
        push_cast; ring, h3, one_mul]
    rw [h2, smul_sub, smul_smul, ← Complex.exp_add]
    simpa using h1
  · have h3 := norm_phase_eq_one (-r) E₁
    rw [norm_smul, show ((r : ℂ) * E₁) * Complex.I = -((-r : ℝ) * E₁) * Complex.I by
      push_cast; ring, h3, one_mul, LinearIsometry.norm_map, norm_smul, norm_neg, Complex.norm_I,
      one_mul]
    exact norm_sub_filterVec_ofBounded_le hp hs (hB n) E₁ b

omit hp hs

/-! ### Filtered operators -/

theorem integrable_conj (hf : Integrable f) (A : E →L[ℂ] E) (x : E) :
    Integrable fun t : ℝ ↦ (f t : ℂ) • V.conj t A x := by
  refine (hf.norm.mul_const (‖A‖ * ‖x‖)).mono' ?_ (.of_forall fun t ↦ ?_)
  · refine (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).smul
      (Continuous.aestronglyMeasurable ?_)
    exact V.continuous_comp continuous_neg (A.continuous.comp (V.continuous x))
  · rw [norm_smul, Complex.norm_real, conj_apply, (V (-t)).norm_map]
    refine mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans_eq ?_) (norm_nonneg _)
    rw [(V t).norm_map]

/-- **The filtered operator** `Ã = ∫ f(t) e^{itH} A e^{-itH} dt`, a strong integral, for an
integrable `f` and a Hamiltonian that may be unbounded. -/
def filter (hf : Integrable f) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ t : ℝ, (f t : ℂ) • V.conj t A x
      map_add' := fun x y ↦ by
        simp only [map_add, smul_add]
        exact integral_add (V.integrable_conj hf A x) (V.integrable_conj hf A y)
      map_smul' := fun a x ↦ by
        simp only [map_smul, RingHom.id_apply, smul_comm _ a]
        exact integral_smul a _ } ((∫ t, |f t|) * ‖A‖) fun x ↦ by
    refine (norm_integral_le_of_norm_le (hf.abs.mul_const (‖A‖ * ‖x‖))
      (.of_forall fun t ↦ ?_)).trans (le_of_eq ?_)
    · rw [norm_smul, Complex.norm_real, conj_apply, (V (-t)).norm_map, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans_eq ?_) (abs_nonneg _)
      rw [(V t).norm_map]
    · rw [integral_mul_const, mul_assoc]

variable (hf : Integrable f) (A : E →L[ℂ] E)

theorem filter_apply (x : E) : V.filter hf A x = ∫ t : ℝ, (f t : ℂ) • V.conj t A x :=
  rfl

theorem norm_filter_le : ‖V.filter hf A‖ ≤ (∫ t, |f t|) * ‖A‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg _)) _

theorem inner_filter (x y : E) :
    ⟪x, V.filter hf A y⟫_ℂ = ∫ t : ℝ, (f t : ℂ) * ⟪x, V.conj t A y⟫_ℂ := by
  rw [filter_apply, ← integral_inner (V.integrable_conj hf A y)]
  simp only [inner_smul_right]

/-- The filtered operator of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_filter {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (V.filter hf A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hA ⊢
  intro x y
  change ⟪V.filter hf A x, y⟫_ℂ = ⟪x, V.filter hf A y⟫_ℂ
  rw [← inner_conj_symm, inner_filter, inner_filter, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, inner_conj_symm, conj_apply]
  congr 1
  have h1 := hA (V t x) (V t y)
  change ⟪A (V t x), V t y⟫_ℂ = ⟪V t x, A (V t y)⟫_ℂ at h1
  rw [V.inner_apply_left, neg_neg, h1, V.inner_apply_left]

/-- An operator that commutes with all `e^{itH} A e^{-itH}` commutes with `Ã`. -/
theorem commute_filter {C : E →L[ℂ] E} (hC : ∀ t, Commute C (V.conj t A)) :
    Commute C (V.filter hf A) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change C (V.filter hf A x) = V.filter hf A (C x)
  rw [filter_apply, ← C.integral_comp_comm (V.integrable_conj hf A x), filter_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h1 := DFunLike.congr_fun (hC t).eq x
  change C (V.conj t A x) = V.conj t A (C x) at h1
  simp only [map_smul, h1]

/-- **Two Hamiltonians**: the filtered operators differ by at most `∫ |f(t)| φ(t) dt`, if the
evolutions differ by at most `φ(t)`. -/
theorem norm_filter_sub_filter_le (U : UnitaryFlow E) {φ : ℝ → ℝ}
    (hφ : ∀ t, ‖V.conj t A - U.conj t A‖ ≤ φ t) (hint : Integrable fun t ↦ |f t| * φ t) :
    ‖V.filter hf A - U.filter hf A‖ ≤ ∫ t, |f t| * φ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun t ↦
    mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hφ t))) fun x ↦ ?_
  rw [sub_apply, filter_apply, filter_apply,
    ← integral_sub (V.integrable_conj hf A x) (U.integrable_conj hf A x), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hint.mul_const _) (.of_forall fun t ↦ ?_)
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((V.conj t A - U.conj t A).le_of_opNorm_le (hφ t) x)
    (abs_nonneg _)

/-! ### The space of low states -/

/-- The group multiplies an eigenvector by a phase. -/
theorem apply_of_mem_graph {w : E} (hw : (w, (E₁ : ℂ) • w) ∈ V.generator.graph) (t : ℝ) :
    V t w = Complex.exp (-(t * E₁) * Complex.I) • w := by
  have hexp : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp ((t * E₁) * Complex.I))
      (Complex.exp ((r * E₁) * Complex.I) * (E₁ * Complex.I)) r := fun r ↦ by
    have h1 := (((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (E₁ : ℂ)).mul_const
      Complex.I).cexp
    simpa using h1
  have hd : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp ((t * E₁) * Complex.I) • V t w) 0 r :=
    fun r ↦ by
      refine ((hexp r).smul (hasDerivAt_of_mem (V.mem_graph_generator.1 hw) r)).congr_deriv ?_
      simp only [map_smul]
      module
  have h1 := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, V.map_zero] at h1
  nth_rw 2 [← h1]
  rw [smul_smul, ← Complex.exp_add]
  simp

/-- On an eigenvector the filtered operator is a filtered vector. -/
theorem filter_apply_of_mem_graph {w : E} (hw : (w, (E₁ : ℂ) • w) ∈ V.generator.graph) :
    V.filter hf A w = V.filterVec f E₁ (A w) := by
  rw [filter_apply, filterVec]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [conj_apply, V.apply_of_mem_graph hw, map_smul, smul_smul]

include hp hs in
/-- **The filtered operator between eigenvectors**: `⟨v, Ã w⟩ = g(E' - E₁) ⟨v, A w⟩` for
`H v = E' v` and `H w = E₁ w`, with the Fourier transform `g` of the filter. -/
theorem inner_filter_of_mem_graph {v w : E} {E' : ℝ}
    (hv : (v, (E' : ℂ) • v) ∈ V.generator.graph) (hw : (w, (E₁ : ℂ) • w) ∈ V.generator.graph) :
    ⟪v, V.filter (integrable_spectralKernel hp hs) A w⟫_ℂ =
      (spectralCutoff p s (E' - E₁) : ℂ) * ⟪v, A w⟫_ℂ := by
  rw [inner_filter, ← integral_spectralKernel_mul_exp hp hs (E' - E₁), ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h1 : ⟪v, V.conj t A w⟫_ℂ = Complex.exp (t * E' * Complex.I) *
      (Complex.exp (-(t * E₁) * Complex.I) * ⟪v, A w⟫_ℂ) := by
    have h2 := V.inner_apply_left t v (A (V t w))
    rw [conj_apply, ← h2, V.apply_of_mem_graph hv, V.apply_of_mem_graph hw, map_smul,
      inner_smul_left, inner_smul_right, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]
  have h2 : Complex.exp (t * ((E' - E₁ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (t * E' * Complex.I) * Complex.exp (-(t * E₁) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h1, h2]
  ring

/-- A closed subspace that is invariant under the group contains the filtered vectors of its
vectors. -/
theorem filterVec_mem {K : Submodule ℂ E} (hK : IsClosed (K : Set E)) (hV : V.Preserves K) {b : E}
    (hb : b ∈ K) : V.filterVec f E₁ b ∈ K := by
  by_cases hi : Integrable fun t : ℝ ↦
      ((f t : ℂ) * Complex.exp (-(t * E₁) * Complex.I)) • V (-t) b
  · let _ : CompleteSpace K := hK.completeSpace_coe
    have h1 : K.starProjection (V.filterVec f E₁ b) = V.filterVec f E₁ b := by
      rw [filterVec, ← K.starProjection.integral_comp_comm hi]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [map_smul, K.starProjection_eq_self_iff.2 (hV (-t) b hb)]
    exact K.starProjection_eq_self_iff.1 h1
  · rw [filterVec, integral_undef hi]
    exact K.zero_mem

include hp hs in
/-- **A filtered vector is a low state**, if there is a gap above the space `W` of low states. Let
`W ⊆ K` be closed subspaces that are invariant under `e^{-itH}`, and let the energy of the vectors
of `K` in the domain of `H` that are orthogonal to `W` be at least `c > E₁ + s`. Then
`∫ f(t) e^{it(H - E₁)} b dt` lies in `W` for every `b` in `K`. -/
theorem filterVec_mem_of_gap {K W : Submodule ℂ E} [W.HasOrthogonalProjection]
    (hK : IsClosed (K : Set E)) (hWK : W ≤ K) (hVK : V.Preserves K) (hVW : V.Preserves W) {c : ℝ}
    (hgap : ∀ x y, (x, y) ∈ V.generator.graph → x ∈ K → x ∈ Wᗮ → c * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re)
    (hE : E₁ + s < c) {b : E} (hb : b ∈ K) : V.filterVec (spectralKernel p s) E₁ b ∈ W := by
  set f := spectralKernel p s
  have hf := integrable_spectralKernel hp hs
  have hP : ∀ t x, W.starProjection (V t x) = V t (W.starProjection x) := fun t x ↦
    hVW.starProjection_apply t x
  set u := V.filterVec f E₁ (b - W.starProjection b) with hu
  have hsub : u = V.filterVec f E₁ b - W.starProjection (V.filterVec f E₁ b) := by
    have h1 := V.map_filterVec (E₁ := E₁) hf (T := 1 - W.starProjection) (fun t x ↦ by
      simp only [sub_apply, one_apply_eq_self, hP, map_sub]) b
    simpa using h1.symm
  have huW : u ∈ Wᗮ := hsub ▸ W.sub_starProjection_mem_orthogonal _
  have huK : u ∈ K :=
    V.filterVec_mem hK hVK (K.sub_mem hb (hWK (W.starProjection_apply_mem _)))
  obtain ⟨y, hy, hyn⟩ := V.exists_mem_graph_filterVec hp hs E₁ (b - W.starProjection b)
  have h1 := hgap _ _ hy huK huW
  have h2 : (⟪u, y⟫_ℂ).re ≤ (E₁ + s) * ‖u‖ ^ 2 := by
    have e1 : ⟪u, y⟫_ℂ = ⟪u, y - (E₁ : ℂ) • u⟫_ℂ + ((E₁ * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      push_cast
      exact (sub_add_cancel _ _).symm
    rw [e1, Complex.add_re, Complex.ofReal_re]
    have h3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u (y - (E₁ : ℂ) • u))
    nlinarith [norm_nonneg u]
  have h3 : u = 0 := by
    by_contra h0
    have h4 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
    nlinarith
  rw [hsub, sub_eq_zero] at h3
  rw [h3]
  exact W.starProjection_apply_mem _

include hp hs in
/-- **The filtered operator maps the space of low states to itself.** Let `W ⊆ K` be closed
subspaces that are invariant under `e^{-itH}`, and let the energy of the vectors of `K` in the
domain of `H` that are orthogonal to `W` be at least `c`. Let `w` be an eigenvector of `H` with an
energy `E₁ < c - s`, and let `A w` lie in `K`. Then `Ã w` lies in `W`. -/
theorem filter_mem {K W : Submodule ℂ E} [W.HasOrthogonalProjection] (hK : IsClosed (K : Set E))
    (hWK : W ≤ K) (hVK : V.Preserves K) (hVW : V.Preserves W) {c : ℝ}
    (hgap : ∀ x y, (x, y) ∈ V.generator.graph → x ∈ K → x ∈ Wᗮ → c * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re)
    {w : E} (hw : (w, (E₁ : ℂ) • w) ∈ V.generator.graph) (hE : E₁ + s < c) (hAw : A w ∈ K) :
    V.filter (integrable_spectralKernel hp hs) A w ∈ W := by
  rw [V.filter_apply_of_mem_graph _ A hw]
  exact V.filterVec_mem_of_gap hp hs hK hWK hVK hVW hgap hE hAw

include hp hs in
/-- **The component of a filtered vector along an eigenvector** with the energy `E'` is multiplied
by the Fourier transform of the filter at `E' - E₁`. -/
theorem inner_filterVec_of_mem_graph {v : E} {E' : ℝ}
    (hv : (v, (E' : ℂ) • v) ∈ V.generator.graph) (b : E) :
    ⟪v, V.filterVec (spectralKernel p s) E₁ b⟫_ℂ =
      (spectralCutoff p s (E' - E₁) : ℂ) * ⟪v, b⟫_ℂ := by
  rw [filterVec, ← integral_inner (V.integrable_filterVec (integrable_spectralKernel hp hs) E₁ b),
    ← integral_spectralKernel_mul_exp hp hs (E' - E₁), ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h1 : ⟪v, V (-t) b⟫_ℂ = Complex.exp (t * E' * Complex.I) * ⟪v, b⟫_ℂ := by
    rw [← V.inner_apply_left, V.apply_of_mem_graph hv, inner_smul_left, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]
  have h2 : Complex.exp (t * ((E' - E₁ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (t * E' * Complex.I) * Complex.exp (-(t * E₁) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [inner_smul_right, h1, h2]
  ring

end ManyBody.UnitaryFlow

end

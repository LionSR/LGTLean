/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilteredFlow
import LGTLean.Net.InvariantSector
import LGTLean.Net.LaplaceResolvent
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The transfer of energy of an operator that is averaged over the time

Let `V t = e^{-itH}` be a strongly continuous unitary group, with a generator `H` that may be
unbounded, `A` a bounded operator and `ψ` an integrable function. The averaged operator is the
strong integral

`B x = ∫ ψ(t) e^{itH} A e^{-itH} x dt` (`ManyBody.UnitaryFlow.smear`).

Let `∫ ψ(t) e^{itω} dt = 0` for `|ω - c| > s`. Then **`B` changes the energy by an amount in
`[c - s, c + s]`**: if `M` is a subspace on which `H` has energies in `[λ - δ, λ + δ]`, then for
`x ∈ M` the vector `B x` has energies in `[λ + c - s - δ, λ + c + s + δ]`, in the form

`‖(H - λ - c) B x‖ ≤ (s + δ') ‖B x‖` for every `δ' > δ`
(`ManyBody.UnitaryFlow.exists_mem_graph_smear`).

So if `H` has no energies at a distance `≤ s + δ` from `λ + c` on the orthogonal complement of a
preserved subspace `K`, then `B x ∈ K` (`ManyBody.UnitaryFlow.smear_mem_of_gap`).

For eigenvectors `x` and the kernels of QICLean this is in `LGTLean/Net/FilteredFlow.lean`. In
arXiv:1412.2970 the transfer of energy is a relation for elements of an algebra with a dynamics that
is continuous in the norm. Here the operators are averaged on the Hilbert space, and only the strong
continuity of the group is used.

*Proof.* On `M` the group is reproduced by a kernel `k` whose Fourier transform is one on
`[λ - δ, λ + δ]` and vanishes outside of `(λ - δ', λ + δ')`: `V t x = ∫ k(w - t) V w x dw`. So
`B x` is an integral over `w` of the vectors `∫ ψ(t) k(w - t) V(-t) A V(w) x dt`, and the Fourier
transform of `t ↦ ψ(t) k(w - t)` vanishes at a distance `> s + δ'` from `λ + c`. For a bounded
generator in the place of the left `H` the statement follows by the functional calculus, and it
passes to the limit.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace FourierTransform SchwartzMap

noncomputable section

namespace ManyBody.UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### The functional calculus of a bounded generator -/

/-- A wave at a real frequency. -/
theorem exp_mul_I_mul {z : ℂ} (hz : z = (z.re : ℂ)) (t : ℝ) :
    Complex.exp (t * Complex.I * z) = Complex.exp (((t * z.re : ℝ) : ℂ) * Complex.I) := by
  congr 1
  push_cast
  rw [← hz]
  ring

/-- **The integral of the group of a bounded generator is a function of the generator.** -/
theorem integral_ofBounded {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {h : ℝ → ℂ} (hc : Continuous h)
    (hi : Integrable h) (b : E) :
    ∫ t, h t • ofBounded H hH (-t) b =
      cfc (fun z : ℂ ↦ ∫ t, h t * Complex.exp (t * Complex.I * z)) H b := by
  have hn : IsStarNormal H := hH.isStarNormal
  have him : ∀ z ∈ spectrum ℂ H, z = (z.re : ℂ) := fun z hz ↦ hH.mem_spectrum_eq_re hz
  set F : ℝ → ℂ → ℂ := fun t z ↦ h t * Complex.exp (t * Complex.I * z) with hF
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]
    fun_prop
  have hFb : ∀ t, ∀ z ∈ spectrum ℂ H, ‖F t z‖ ≤ ‖h t‖ := fun t z hz ↦ by
    have h1 : ‖Complex.exp (t * Complex.I * z)‖ = 1 := by
      rw [him z hz, show (t : ℂ) * Complex.I * (z.re : ℂ) = ((t * z.re : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [hF]
    rw [norm_mul, h1, mul_one]
  have h1 := cfc_integral (μ := volume) F (fun t ↦ ‖h t‖) H hFc.continuousOn
    (.of_forall hFb) hi.norm.hasFiniteIntegral hn
  have h2 : Integrable fun t ↦ cfc (F t) H :=
    integrable_cfc F (fun t ↦ ‖h t‖) H hFc.continuousOn (.of_forall hFb)
      hi.norm.hasFiniteIntegral hn
  have h3 : ∀ t : ℝ, cfc (F t) H b = h t • ofBounded H hH (-t) b := fun t ↦ by
    have e1 : cfc (F t) H = h t • cfc (fun z ↦ Complex.exp (t * Complex.I * z)) H :=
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
  rw [h1]
  have h5 := (ContinuousLinearMap.apply ℂ E b).integral_comp_comm h2
  simp only [ContinuousLinearMap.apply_apply] at h5
  rw [← h5]
  exact integral_congr_ae (.of_forall fun t ↦ (h3 t).symm)

/-! ### A kernel that reproduces a band -/

/-- **A kernel with a Fourier transform that is one on an interval**, and vanishes outside of a
larger one. -/
theorem exists_plateau_kernel (lam : ℝ) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < δ') :
    ∃ k S : ℝ → ℂ, Continuous k ∧ Integrable k ∧ Continuous S ∧ Integrable S ∧
      (∀ v, δ' ≤ |2 * Real.pi * v - lam| → S v = 0) ∧
      (∀ r : ℝ, k r = ∫ v : ℝ, S v * Complex.exp (((2 * Real.pi * v * r : ℝ) : ℂ) * Complex.I)) ∧
      (∀ ν : ℝ, ∫ r : ℝ, k r * Complex.exp (((-(r * ν) : ℝ) : ℂ) * Complex.I) =
        S (ν / (2 * Real.pi))) ∧
      ∀ ν : ℝ, |ν - lam| ≤ δ →
        ∫ r : ℝ, k r * Complex.exp (((-(r * ν) : ℝ) : ℂ) * Complex.I) = 1 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨δ₁, h1, h2⟩ := exists_between hδ'
  let b : ContDiffBump (lam / (2 * Real.pi)) :=
    ⟨δ₁ / (2 * Real.pi), δ' / (2 * Real.pi), div_pos (hδ.trans_lt h1) hpi,
      div_lt_div_of_pos_right h2 hpi⟩
  have hdist : ∀ v, dist v (lam / (2 * Real.pi)) = |2 * Real.pi * v - lam| / (2 * Real.pi) :=
    fun v ↦ by
      rw [Real.dist_eq, ← abs_of_pos hpi, ← abs_div, abs_of_pos hpi]
      congr 1
      field_simp
  have hbs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun v ↦ (b v : ℂ) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hbc : HasCompactSupport fun v ↦ (b v : ℂ) := 
    b.hasCompactSupport.comp_left (g := fun x : ℝ ↦ (x : ℂ)) Complex.ofReal_zero
  let S : 𝓢(ℝ, ℂ) := hbc.toSchwartzMap hbs
  have hS : ∀ v, S v = (b v : ℂ) := fun _ ↦ rfl
  have hk : ∀ r : ℝ, (𝓕⁻ S) r =
      ∫ v : ℝ, S v * Complex.exp (((2 * Real.pi * v * r : ℝ) : ℂ) * Complex.I) := fun r ↦ by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 3
    push_cast
    ring
  let k : 𝓢(ℝ, ℂ) := 𝓕⁻ S
  have hF : ∀ ν : ℝ, ∫ r : ℝ, k r * Complex.exp (((-(r * ν) : ℝ) : ℂ) * Complex.I) =
      S (ν / (2 * Real.pi)) := fun ν ↦ by
    have h3 : (𝓕 k) (ν / (2 * Real.pi)) = S (ν / (2 * Real.pi)) := by
      rw [FourierTransform.fourier_fourierInv_eq]
    rw [← h3, SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 3
    push_cast
    field_simp
  refine ⟨k, S, k.continuous, k.integrable, S.continuous, S.integrable, fun v hv ↦ ?_, hk, hF,
    fun ν hν ↦ ?_⟩
  · rw [hS, b.zero_of_le_dist, Complex.ofReal_zero]
    rw [hdist]
    exact div_le_div_of_nonneg_right hv hpi.le
  · rw [hF, hS, b.one_of_mem_closedBall, Complex.ofReal_one]
    rw [Metric.mem_closedBall, hdist]
    refine div_le_div_of_nonneg_right ?_ hpi.le
    rw [mul_div_cancel₀ _ hpi.ne']
    exact hν.trans h1.le

/-- **A filter of energies**: a function whose Fourier transform is one at a distance `≤ δ` from `c`
and zero at a distance `> s`. -/
theorem exists_energy_filter (c : ℝ) {δ s : ℝ} (hδ : 0 ≤ δ) (hs : δ < s) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧ Integrable ψ ∧
      (∀ ω : ℝ, s < |ω - c| → ∫ t : ℝ, ψ t * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 0) ∧
      ∀ ω : ℝ, |ω - c| ≤ δ → ∫ t : ℝ, ψ t * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 1 := by
  obtain ⟨k, S, h1, h2, -, -, h3, -, h4, h5⟩ := exists_plateau_kernel c hδ hs
  have h6 : ∀ ω : ℝ, ∫ t : ℝ, k (-t) * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) =
      ∫ r : ℝ, k r * Complex.exp (((-(r * ω) : ℝ) : ℂ) * Complex.I) := fun ω ↦ by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    beta_reduce
    rw [neg_neg, neg_mul]
  refine ⟨fun t ↦ k (-t), h1.comp continuous_neg, h2.comp_neg, fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
  · rw [h6, h4, h3]
    rw [mul_div_cancel₀ _ (by positivity)]
    exact hω.le
  · rw [h6, h5 ω hω]

omit [CompleteSpace E] in
/-- **The generator on a band is bounded.** If every vector `x` of a closed preserved subspace is in
the domain, with `‖(H - λ) x‖ ≤ δ ‖x‖`, the group there has a bounded generator. -/
theorem exists_bounded_generator {V : UnitaryFlow E} {M : Submodule ℂ E} [CompleteSpace M]
    (hM : V.Preserves M) {lam δ : ℝ} (hδ : 0 ≤ δ) (hMδ : ∀ x ∈ M, ∃ y ∈ M,
      (x, y) ∈ V.generator.graph ∧ ‖y - (lam : ℂ) • x‖ ≤ δ * ‖x‖) :
    ∃ (D : M →L[ℂ] M) (hD : IsSelfAdjoint D), V.restrict hM = ofBounded D hD ∧
      ∀ z ∈ spectrum ℂ D, |z.re - lam| ≤ δ := by
  have hdom : ∀ x : M, (x : E) ∈ V.generator.domain := fun x ↦ by
    obtain ⟨y, -, hxy, -⟩ := hMδ x x.property
    exact LinearPMap.mem_domain_of_mem_graph hxy
  have hval : ∀ x : M, V.generator ⟨x, hdom x⟩ ∈ M ∧
      ‖V.generator ⟨x, hdom x⟩ - (lam : ℂ) • (x : E)‖ ≤ δ * ‖x‖ := fun x ↦ by
    obtain ⟨y, hy, hxy, hn⟩ := hMδ x x.property
    have h1 : V.generator ⟨x, hdom x⟩ = y :=
      LinearPMap.mem_graph_snd_inj _ (V.generator.mem_graph ⟨x, hdom x⟩) hxy rfl
    rw [h1]
    exact ⟨hy, hn⟩
  let D₀ : M →ₗ[ℂ] M :=
    { toFun := fun x ↦ ⟨V.generator ⟨x, hdom x⟩, (hval x).1⟩
      map_add' := fun x y ↦ Subtype.ext (V.generator.map_add ⟨x, hdom x⟩ ⟨y, hdom y⟩)
      map_smul' := fun a x ↦ Subtype.ext (V.generator.map_smul a ⟨x, hdom x⟩) }
  have hlam : ∀ x : M, ‖D₀ x - (lam : ℂ) • x‖ ≤ δ * ‖x‖ := fun x ↦ (hval x).2
  let D : M →L[ℂ] M := D₀.mkContinuous (|lam| + δ) fun x ↦ by
    have h1 := norm_add_le (D₀ x - (lam : ℂ) • x) ((lam : ℂ) • x)
    rw [sub_add_cancel, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [hlam x]
  have hgr : ∀ x : M, (x, D x) ∈ (V.restrict hM).generator.graph := fun x ↦
    (mem_generator_graph_restrict hM).2 (V.generator.mem_graph ⟨x, hdom x⟩)
  have hD : IsSelfAdjoint D := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    exact inner_comm_of_mem_graph (hgr y) (hgr x)
  refine ⟨D, hD, UnitaryFlow.ext fun t x ↦ ?_, fun z hz ↦ ?_⟩
  · have h0 := map_flow_of_mem_graph (V := V.restrict hM) (A := ContinuousLinearMap.id ℂ M)
      (W := ofBounded D hD) (fun x y hxy ↦ ?_) t x
    · exact h0
    change (x, y) ∈ (ofBounded D hD).generator.graph
    have h1 : y = D x := LinearPMap.mem_graph_snd_inj _ hxy (hgr x) rfl
    rw [h1, mem_graph_generator]
    exact mem_generatorGraph_ofBounded D hD x
  · have h1 : z - lam ∈ spectrum ℂ (-algebraMap ℂ (M →L[ℂ] M) lam + D) :=
      spectrum.add_mem_iff.1 (by rwa [sub_add_cancel])
    have hnt : Nontrivial (M →L[ℂ] M) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hz (isUnit_of_subsingleton _)
    have h2 := spectrum.norm_le_norm_of_mem h1
    have h3 : ‖-algebraMap ℂ (M →L[ℂ] M) lam + D‖ ≤ δ := by
      refine ContinuousLinearMap.opNorm_le_bound _ hδ fun x ↦ ?_
      have h4 : (-algebraMap ℂ (M →L[ℂ] M) lam + D) x = D₀ x - (lam : ℂ) • x := by
        rw [Algebra.algebraMap_eq_smul_one]
        change -((lam : ℂ) • x) + D₀ x = _
        abel
      rw [h4]
      exact hlam x
    have h4 := (Complex.abs_re_le_norm _).trans (h2.trans h3)
    simpa using h4

/-- **The kernel reproduces the group on the band.** -/
theorem eq_integral_of_band {V : UnitaryFlow E} {M : Submodule ℂ E} [CompleteSpace M]
    (hM : V.Preserves M) {lam δ : ℝ} (hδ : 0 ≤ δ) (hMδ : ∀ x ∈ M, ∃ y ∈ M,
      (x, y) ∈ V.generator.graph ∧ ‖y - (lam : ℂ) • x‖ ≤ δ * ‖x‖) {k : ℝ → ℂ} (hk : Continuous k)
    (hki : Integrable k) (hk1 : ∀ ν : ℝ, |ν - lam| ≤ δ →
      ∫ r : ℝ, k r * Complex.exp (((-(r * ν) : ℝ) : ℂ) * Complex.I) = 1) {x : E} (hx : x ∈ M)
    (t : ℝ) : V t x = ∫ w, k (w - t) • V w x := by
  have key : ∀ x ∈ M, x = ∫ r, k r • V r x := fun x hx ↦ by
    obtain ⟨D, hD, hVD, hspec⟩ := exists_bounded_generator hM hδ hMδ
    have h1 := integral_ofBounded hD (h := fun t ↦ k (-t)) (hk.comp continuous_neg) hki.comp_neg
      ⟨x, hx⟩
    have h2 : cfc (fun z : ℂ ↦ ∫ t : ℝ, k (-t) * Complex.exp (t * Complex.I * z)) D = 1 := by
      have hn : IsStarNormal D := hD.isStarNormal
      rw [← cfc_const_one ℂ D]
      refine cfc_congr fun z hz ↦ ?_
      rw [← hk1 z.re (hspec z hz), ← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      beta_reduce
      rw [exp_mul_I_mul (hD.mem_spectrum_eq_re hz), neg_mul, neg_neg]
    rw [h2, ← hVD] at h1
    have h3 := congrArg M.subtypeL h1
    rw [← M.subtypeL.integral_comp_comm] at h3
    · refine h3.symm.trans ?_
      rw [← integral_neg_eq_self (fun r ↦ k r • V r x)]
      rfl
    · refine (hki.comp_neg.norm.mul_const ‖(⟨x, hx⟩ : M)‖).mono' ?_ (.of_forall fun t ↦ ?_)
      · exact ((hk.comp continuous_neg).smul
          (((V.restrict hM).continuous _).comp continuous_neg)).aestronglyMeasurable
      · rw [norm_smul, LinearIsometry.norm_map]
  rw [← integral_add_right_eq_self (fun w ↦ k (w - t) • V w x) t]
  conv_lhs => rw [key _ (hM t x hx)]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  beta_reduce
  rw [add_sub_cancel_right, V.map_add]

/-! ### The averaged operator -/

omit [CompleteSpace E] in
theorem integrable_smear (V : UnitaryFlow E) {ψ : ℝ → ℂ} (hψ : Integrable ψ) (A : E →L[ℂ] E)
    (x : E) : Integrable fun t ↦ ψ t • V (-t) (A (V t x)) := by
  refine (hψ.norm.mul_const (‖A‖ * ‖x‖)).mono' ?_ (.of_forall fun t ↦ ?_)
  · refine hψ.aestronglyMeasurable.smul (Continuous.aestronglyMeasurable ?_)
    exact V.continuous_comp continuous_neg (A.continuous.comp (V.continuous x))
  · rw [norm_smul, (V (-t)).norm_map]
    refine mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans_eq ?_) (norm_nonneg _)
    rw [(V t).norm_map]

/-- **The averaged operator** `∫ ψ(t) V(-t) A V(t) dt`, as a strong integral. For a real `ψ` it is
`ManyBody.UnitaryFlow.filter`. -/
def smear (V : UnitaryFlow E) {ψ : ℝ → ℂ} (hψ : Integrable ψ) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ t, ψ t • V (-t) (A (V t x))
      map_add' := fun x y ↦ by
        simp only [map_add, smul_add]
        exact integral_add (V.integrable_smear hψ A x) (V.integrable_smear hψ A y)
      map_smul' := fun a x ↦ by
        simp only [map_smul, RingHom.id_apply, smul_comm _ a]
        exact integral_smul a _ } ((∫ t, ‖ψ t‖) * ‖A‖) fun x ↦ by
    refine (norm_integral_le_of_norm_le (hψ.norm.mul_const (‖A‖ * ‖x‖))
      (.of_forall fun t ↦ ?_)).trans (by rw [integral_mul_const, mul_assoc])
    rw [norm_smul, (V (-t)).norm_map]
    refine mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans_eq ?_) (norm_nonneg _)
    rw [(V t).norm_map]

variable (V : UnitaryFlow E) {ψ : ℝ → ℂ} (hψ : Integrable ψ) (A : E →L[ℂ] E)

omit [CompleteSpace E] in
theorem smear_apply (x : E) : V.smear hψ A x = ∫ t, ψ t • V (-t) (A (V t x)) := rfl

omit [CompleteSpace E] in
theorem norm_smear_le : ‖V.smear hψ A‖ ≤ (∫ t, ‖ψ t‖) * ‖A‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)) _

/-- The adjoint of the averaged operator. -/
theorem adjoint_smear (hψ' : Integrable fun t ↦ (starRingEnd ℂ) (ψ t)) :
    ContinuousLinearMap.adjoint (V.smear hψ A) =
      V.smear hψ' (ContinuousLinearMap.adjoint A) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  have h1 := V.integrable_smear hψ A y
  have h2 := V.integrable_smear hψ' (ContinuousLinearMap.adjoint A) x
  rw [smear_apply, smear_apply, ← integral_inner h1, ← inner_conj_symm, ← integral_inner h2,
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [inner_conj_symm, inner_smul_left, inner_smul_right, Complex.conj_conj, V.inner_apply_left,
    ContinuousLinearMap.adjoint_inner_left, neg_neg, V.inner_apply_left]

/-- Bounded operators that commute with the group. -/
theorem smear_comp {T : E →L[ℂ] E} (hT : ∀ t x, T (V t x) = V t (T x)) (x : E) :
    V.smear hψ (T ∘L A) x = T (V.smear hψ A x) := by
  rw [smear_apply, smear_apply, ← T.integral_comp_comm (V.integrable_smear hψ A x)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [map_smul, hT]
  rfl

/-! ### The transfer of energy -/

/-- The Fourier transform of `ψ(t) k(w - t)`. -/
theorem integral_mul_kernel_eq_zero {k S : ℝ → ℂ} {c s lam δ' : ℝ} (hψ : Integrable ψ)
    (hψs : ∀ ω : ℝ, s < |ω - c| → ∫ t : ℝ, ψ t * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 0)
    (hSi : Integrable S) (hS0 : ∀ v, δ' ≤ |2 * Real.pi * v - lam| → S v = 0)
    (hkS : ∀ r : ℝ, k r = ∫ v : ℝ, S v * Complex.exp (((2 * Real.pi * v * r : ℝ) : ℂ) * Complex.I))
    (w : ℝ) {ω : ℝ} (hω : s + δ' ≤ |ω - (lam + c)|) :
    ∫ t : ℝ, ψ t * k (w - t) * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 0 := by
  set F : ℝ → ℝ → ℂ := fun t v ↦ (ψ t * S v) *
    Complex.exp (((2 * Real.pi * v * (w - t) + t * ω : ℝ) : ℂ) * Complex.I) with hF
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hψ.mul_prod hSi).norm.mono' ?_ (.of_forall fun p ↦ ?_)
    · refine (hψ.mul_prod hSi).aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      fun_prop
    · simp only [hF, Function.uncurry]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 : ∀ t, ψ t * k (w - t) * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = ∫ v, F t v :=
    fun t ↦ by
      rw [hkS, ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp only [hF]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
  simp only [h1]
  rw [integral_integral_swap hint]
  refine integral_eq_zero_of_ae (.of_forall fun v ↦ ?_)
  change ∫ t, F t v = 0
  by_cases hv : δ' ≤ |2 * Real.pi * v - lam|
  · simp only [hF, hS0 v hv, mul_zero, zero_mul, integral_zero]
  · have h2 : s < |ω - 2 * Real.pi * v - c| := by
      have h3 := abs_sub_abs_le_abs_sub (ω - (lam + c)) (2 * Real.pi * v - lam)
      have h4 : ω - (lam + c) - (2 * Real.pi * v - lam) = ω - 2 * Real.pi * v - c := by ring
      rw [h4] at h3
      linarith [not_le.1 hv]
    have h5 : ∀ t, F t v = S v * Complex.exp (((2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I) *
        (ψ t * Complex.exp (((t * (ω - 2 * Real.pi * v) : ℝ) : ℂ) * Complex.I)) := fun t ↦ by
      simp only [hF]
      rw [show 2 * Real.pi * v * (w - t) + t * ω =
        2 * Real.pi * v * w + t * (ω - 2 * Real.pi * v) by ring, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      ring
    simp only [h5]
    rw [integral_const_mul, hψs _ h2, mul_zero]

/-- The Fourier transform as a function of a bounded self-adjoint operator. -/
theorem continuousOn_integral_exp {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {h : ℝ → ℂ}
    (hi : Integrable h) :
    ContinuousOn (fun z : ℂ ↦ ∫ t : ℝ, h t * Complex.exp (t * Complex.I * z)) (spectrum ℂ H) := by
  have h1 : Continuous fun z : ℂ ↦
      ∫ t : ℝ, h t * Complex.exp (((t * z.re : ℝ) : ℂ) * Complex.I) := by
    refine continuous_of_dominated (bound := fun t ↦ ‖h t‖) (fun z ↦ ?_)
      (fun z ↦ .of_forall fun t ↦ ?_) hi.norm (.of_forall fun t ↦ by fun_prop)
    · exact hi.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine h1.continuousOn.congr fun z hz ↦ ?_
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  beta_reduce
  rw [exp_mul_I_mul (hH.mem_spectrum_eq_re hz)]

/-- An integral of the group of a bounded generator without energies where `ℓ` is not zero. -/
theorem cfc_integral_ofBounded_eq_zero {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {h : ℝ → ℂ}
    (hc : Continuous h) (hi : Integrable h) {ℓ : ℂ → ℂ} (hℓ : Continuous ℓ)
    (h0 : ∀ z : ℂ, z = z.re → ℓ z = 0 ∨
      ∫ t : ℝ, h t * Complex.exp (((t * z.re : ℝ) : ℂ) * Complex.I) = 0) (b : E) :
    cfc ℓ H (∫ t, h t • ofBounded H hH (-t) b) = 0 := by
  have hn : IsStarNormal H := hH.isStarNormal
  have h4 : cfc ℓ H * cfc (fun z : ℂ ↦ ∫ t : ℝ, h t * Complex.exp (t * Complex.I * z)) H = 0 := by
    rw [← cfc_mul ℓ _ H hℓ.continuousOn (continuousOn_integral_exp hH hi), ← cfc_const_zero ℂ H]
    refine cfc_congr fun ζ hζ ↦ ?_
    have him := hH.mem_spectrum_eq_re hζ
    change ℓ ζ * ∫ t : ℝ, h t * Complex.exp (t * Complex.I * ζ) = 0
    simp only [exp_mul_I_mul him]
    rcases h0 ζ him with h5 | h5
    · rw [h5, zero_mul]
    · rw [h5, mul_zero]
  rw [integral_ofBounded hH hc hi]
  exact DFunLike.congr_fun h4 b

include hψ in
/-- **The transfer of energy for a bounded generator** of the group on the left. -/
theorem norm_sub_smear_ofBounded_le {M : Submodule ℂ E} [CompleteSpace M] (hM : V.Preserves M)
    {lam δ δ' c s : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < δ') (hs : 0 ≤ s) (hMδ : ∀ x ∈ M, ∃ y ∈ M,
      (x, y) ∈ V.generator.graph ∧ ‖y - (lam : ℂ) • x‖ ≤ δ * ‖x‖) (hψc : Continuous ψ)
    (hψs : ∀ ω : ℝ, s < |ω - c| → ∫ t : ℝ, ψ t * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 0)
    {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {x : E} (hx : x ∈ M) :
    ‖H (∫ t, ψ t • ofBounded H hH (-t) (A (V t x))) -
        ((lam + c : ℝ) : ℂ) • ∫ t, ψ t • ofBounded H hH (-t) (A (V t x))‖ ≤
      (s + δ') * ‖∫ t, ψ t • ofBounded H hH (-t) (A (V t x))‖ := by
  have hn : IsStarNormal H := hH.isStarNormal
  obtain ⟨k, S, hkc, hki, -, hSi, hS0, hkS, -, hk1⟩ := exists_plateau_kernel lam hδ hδ'
  have hrep := eq_integral_of_band hM hδ hMδ hkc hki hk1 hx
  set U := ofBounded H hH
  set z := ∫ t, ψ t • U (-t) (A (V t x)) with hz
  set g : ℂ → ℂ := fun z ↦ ((max (-(s + δ')) (min (s + δ') (z.re - (lam + c))) : ℝ) : ℂ) with hg
  have hgc : Continuous g := by fun_prop
  set ℓ : ℂ → ℂ := fun z ↦ z - ((lam + c : ℝ) : ℂ) - g z with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  -- the double integral
  set F : ℝ → ℝ → E := fun w t ↦ (ψ t * k (w - t)) • U (-t) (A (V w x)) with hF
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ ψ p.2 * k (p.1 - p.2)) (volume.prod volume) :=
      hψ.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hki
    refine (h1.norm.mul_const (‖A‖ * ‖x‖)).mono' ?_ (.of_forall fun p ↦ ?_)
    · refine h1.aestronglyMeasurable.smul (Continuous.aestronglyMeasurable ?_)
      exact U.continuous_comp (continuous_snd.neg)
        (A.continuous.comp ((V.continuous x).comp continuous_fst))
    · simp only [hF, Function.uncurry]
      rw [norm_smul, LinearIsometry.norm_map]
      gcongr
      exact (A.le_opNorm _).trans_eq (by rw [LinearIsometry.norm_map])
  have h1 : z = ∫ w, ∫ t, F w t := by
    rw [integral_integral_swap hFi, hz]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have h2 : Integrable fun w ↦ k (w - t) • V w x := by
      refine ((hki.comp_sub_right t).norm.mul_const ‖x‖).mono' ?_ (.of_forall fun w ↦ ?_)
      · exact ((hkc.comp (by fun_prop)).smul (V.continuous x)).aestronglyMeasurable
      · rw [norm_smul, LinearIsometry.norm_map]
    have h3 := ((U (-t)).toContinuousLinearMap ∘L A).integral_comp_comm h2
    rw [← hrep] at h3
    change ψ t • U (-t) (A (V t x)) = ∫ w, F w t
    rw [show U (-t) (A (V t x)) = ((U (-t)).toContinuousLinearMap ∘L A) (V t x) from rfl, ← h3,
      ← integral_smul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [hF, map_smul, smul_smul]
    rfl
  have h2 : ∀ w, cfc ℓ H (∫ t, F w t) = 0 := fun w ↦ by
    have hhi : Integrable fun t ↦ ψ t * k (w - t) := by
      obtain ⟨C, hC⟩ : ∃ C, ∀ r, ‖k r‖ ≤ C := ⟨∫ v, ‖S v‖, fun r ↦ by
        rw [hkS]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]⟩
      refine (hψ.norm.mul_const C).mono' (hψc.mul (hkc.comp (by fun_prop))).aestronglyMeasurable
        (.of_forall fun t ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    refine cfc_integral_ofBounded_eq_zero hH (hψc.mul (hkc.comp (by fun_prop))) hhi hℓc
      (fun ζ him ↦ ?_) (A (V w x))
    by_cases h5 : s + δ' ≤ |ζ.re - (lam + c)|
    · exact .inr (integral_mul_kernel_eq_zero hψ hψs hSi hS0 hkS w h5)
    · have h6 := abs_lt.1 (not_le.1 h5)
      left
      simp only [hℓ, hg]
      rw [min_eq_right h6.2.le, max_eq_right h6.1.le]
      push_cast
      rw [← him]
      ring
  have h3 : cfc ℓ H z = 0 := by
    rw [h1]
    exact ((cfc ℓ H).integral_comp_comm hFi.integral_prod_left).symm.trans
      (integral_eq_zero_of_ae (.of_forall h2))
  have h4 : H z - ((lam + c : ℝ) : ℂ) • z = cfc g H z := by
    have e1 : cfc ℓ H = H - ((lam + c : ℝ) : ℂ) • 1 - cfc g H := by
      rw [cfc_sub (fun z : ℂ ↦ z - ((lam + c : ℝ) : ℂ)) g H (by fun_prop) hgc.continuousOn,
        cfc_sub (fun z : ℂ ↦ z) (fun _ ↦ ((lam + c : ℝ) : ℂ)) H, cfc_id' ℂ H, cfc_const _ H,
        Algebra.algebraMap_eq_smul_one]
    rw [e1] at h3
    exact sub_eq_zero.1 h3
  rw [h4]
  have hs' : 0 ≤ s + δ' := by linarith
  refine (cfc g H).le_of_opNorm_le (norm_cfc_le hs' fun z _ ↦ ?_) _
  simp only [hg]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **The transfer of energy.** Let `M` be a closed preserved subspace with the energies in
`[λ - δ, λ + δ]`, and let the Fourier transform of `ψ` vanish at a distance larger than `s` from
`c`. For `x ∈ M` the vector `B x`, with the averaged operator `B`, is in the domain of `H`, and
`‖(H - λ - c) B x‖ ≤ (s + δ') ‖B x‖` for every `δ' > δ`. -/
theorem exists_mem_graph_smear {M : Submodule ℂ E} [CompleteSpace M] (hM : V.Preserves M)
    {lam δ δ' c s : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < δ') (hs : 0 ≤ s) (hMδ : ∀ x ∈ M, ∃ y ∈ M,
      (x, y) ∈ V.generator.graph ∧ ‖y - (lam : ℂ) • x‖ ≤ δ * ‖x‖) (hψc : Continuous ψ)
    (hψs : ∀ ω : ℝ, s < |ω - c| → ∫ t : ℝ, ψ t * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 0)
    {x : E} (hx : x ∈ M) : ∃ y, (V.smear hψ A x, y) ∈ V.generator.graph ∧
      ‖y - ((lam + c : ℝ) : ℂ) • V.smear hψ A x‖ ≤ (s + δ') * ‖V.smear hψ A x‖ := by
  obtain ⟨B, hB, hlim⟩ := V.exists_tendsto_ofBounded
  have hs' : 0 ≤ s + δ' := by linarith
  refine V.exists_mem_graph_of_lipschitz (by positivity) fun t ↦ ?_
  set u : ℕ → E := fun n ↦ ∫ t, ψ t • ofBounded (B n) (hB n) (-t) (A (V t x)) with hu
  have hulim : Tendsto u atTop (𝓝 (V.smear hψ A x)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖ψ t‖ * (‖A‖ * ‖x‖)) (fun n ↦ ?_)
      (hψ.norm.mul_const _) (fun n ↦ .of_forall fun t ↦ ?_)
      (.of_forall fun t ↦ (hlim (-t) _).const_smul _)
    · exact (hψc.smul ((ofBounded (B n) (hB n)).continuous_comp continuous_neg
        (A.continuous.comp (V.continuous x)))).aestronglyMeasurable
    · rw [norm_smul, LinearIsometry.norm_map]
      gcongr
      exact (A.le_opNorm _).trans_eq (by rw [LinearIsometry.norm_map])
  refine le_of_tendsto_of_tendsto ((tendsto_isometry_apply (hlim t) hulim).sub
    (hulim.const_smul _)).norm ((hulim.norm.const_mul (s + δ')).mul_const |t|)
      (.of_forall fun n ↦ ?_)
  have h1 := V.norm_sub_smear_ofBounded_le hψ A hM hδ hδ' hs hMδ hψc hψs (hB n) hx
  have h2 : (u n, B n (u n)) ∈ (ofBounded (B n) (hB n)).generator.graph :=
    (mem_graph_generator _).2 (mem_generatorGraph_ofBounded (B n) (hB n) (u n))
  have h3 := mem_generator_graph_rotate (V := ofBounded (B n) (hB n)) (lam + c) h2
  have h4 := norm_apply_sub_apply_le
    (((ofBounded (B n) (hB n)).rotate (lam + c)).mem_graph_generator.1 h3) 0 t
  rw [UnitaryFlow.map_zero, norm_smul, norm_neg, Complex.norm_I, one_mul, sub_zero] at h4
  have h5 : ofBounded (B n) (hB n) t (u n) -
      Complex.exp (-(t * ((lam + c : ℝ) : ℂ)) * Complex.I) • u n =
      Complex.exp (-(t * ((lam + c : ℝ) : ℂ)) * Complex.I) •
        (((ofBounded (B n) (hB n)).rotate (lam + c)) t (u n) - u n) := by
    rw [UnitaryFlow.rotate_apply, smul_sub, smul_smul, ← Complex.exp_add]
    have h6 : -((t : ℂ) * ((lam + c : ℝ) : ℂ)) * Complex.I +
        (((lam + c) * t : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [h6, Complex.exp_zero, one_smul]
  change ‖ofBounded (B n) (hB n) t (u n) -
    Complex.exp (-(t * ((lam + c : ℝ) : ℂ)) * Complex.I) • u n‖ ≤ (s + δ') * ‖u n‖ * |t|
  rw [h5, norm_smul, norm_phase_eq_one, one_mul]
  exact h4.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg t))

/-- **The averaged operator maps the band to a subspace `K`**, if on the orthogonal complement of
`K` there are no energies at a distance `≤ s + δ` from `λ + c`. -/
theorem smear_mem_of_gap {M K : Submodule ℂ E} [CompleteSpace M] [K.HasOrthogonalProjection]
    (hM : V.Preserves M) (hK : V.Preserves K) {lam δ c s ρ : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hMδ : ∀ x ∈ M, ∃ y ∈ M, (x, y) ∈ V.generator.graph ∧ ‖y - (lam : ℂ) • x‖ ≤ δ * ‖x‖)
    (hψc : Continuous ψ)
    (hψs : ∀ ω : ℝ, s < |ω - c| → ∫ t : ℝ, ψ t * Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) = 0)
    (hρ : s + δ < ρ) (hgap : ∀ u w, (u, w) ∈ V.generator.graph → u ∈ Kᗮ →
      ρ * ‖u‖ ≤ ‖w - ((lam + c : ℝ) : ℂ) • u‖) {x : E} (hx : x ∈ M) : V.smear hψ A x ∈ K := by
  obtain ⟨δ', h1, h2⟩ := exists_between (show δ < ρ - s by linarith)
  set T : E →L[ℂ] E := 1 - K.starProjection with hT
  have hTV : ∀ t x, T (V t x) = V t (T x) := fun t x ↦ by
    change V t x - K.starProjection (V t x) = V t (x - K.starProjection x)
    rw [hK.starProjection_apply, map_sub]
  obtain ⟨y, hy, hn⟩ := V.exists_mem_graph_smear hψ (T ∘L A) hM hδ h1 hs hMδ hψc hψs hx
  rw [V.smear_comp hψ A hTV] at hy hn
  have h3 := hgap _ _ hy (K.sub_starProjection_mem_orthogonal _)
  have h4 : T (V.smear hψ A x) = 0 := by
    rw [← norm_le_zero_iff]
    by_contra! h5
    nlinarith
  exact K.starProjection_eq_self_iff.1 (sub_eq_zero.1 h4).symm

end ManyBody.UnitaryFlow

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TwoSidedFlow
import LGTLean.Net.GNSFlow
import LGTLean.Net.GNSSymmetry
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# The spectrum is closed under addition

Let `ω` be an invariant state of a C*-algebra with the dynamics `τ_t`, and let `H` be the generator
of the dynamics in the Hilbert space of `ω`, with `0` as a simple lowest eigenvalue and a gap. Let
`α_i` be endomorphisms of the algebra that leave `ω` invariant and commute with `τ_t`, such as
translations, with

  `‖α_i(X) Y - Y α_i(X)‖ → 0` for all `X` and `Y`.

Then two excitations that are moved apart do not influence each other:

* `ω(Y α_i(X)) → ω(Y) ω(X)` (`ManyBody.IsStateFlow.tendsto_cluster`); this needs the gap;
* `⟪X₁ α_i(X₂) Ω, V t X₁' α_i(X₂') Ω⟫ → ⟪X₁ Ω, V t X₁' Ω⟫ ⟪X₂ Ω, V t X₂' Ω⟫`
  (`ManyBody.IsStateFlow.tendsto_inner_mul`);
* **if `E₁` and `E₂` are in the spectrum of `H`, then so is `E₁ + E₂`**
  (`ManyBody.IsStateFlow.add_mem_spectrumSet`), and so is every finite sum of points of the spectrum
  (`ManyBody.IsStateFlow.sum_mem_spectrumSet`).

This is known: for lattice spin systems with a dynamics of finite velocity the additivity of the
spectrum of energies and momenta is a proposition of arXiv:1412.2970. Here only the energies are
treated, and nothing is assumed of the rate of the decay of the commutators.

The last step is a statement on unitary groups (`ManyBody.UnitaryFlow.add_mem_spectrumSet`): if the
products `⟪x₁, V₁ t x₁⟫ ⟪x₂, V₂ t x₂⟫` are limits of matrix elements `⟪ψ_i, V t ψ_i⟫`, then the
spectrum of the generator of `V` contains the sums of the points of the spectra of the two others.
-/

open Filter MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

namespace UnitaryFlow

/-! ### Sums of energies of unitary groups -/

/-- Laplace transforms of bounded functions that converge at every time. -/
theorem tendsto_integral_exp_mul {I : Type*} {l : Filter I} [l.IsCountablyGenerated] {z : ℂ}
    (hz : 0 < z.re) {φ : I → ℝ → ℂ} {φ₀ : ℝ → ℂ} {B : ℝ} (hc : ∀ i, Continuous (φ i))
    (hB : ∀ᶠ i in l, ∀ t, ‖φ i t‖ ≤ B) (h : ∀ t, Tendsto (fun i ↦ φ i t) l (𝓝 (φ₀ t))) :
    Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * φ i t) l
      (𝓝 (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * φ₀ t)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ Real.exp (-z.re * t) * B) (Eventually.of_forall fun i ↦ ?_) ?_
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hz) 0).mul_const B)
    (Eventually.of_forall fun t ↦ (h t).const_mul _)
  · have := hc i
    exact (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(z * t)) * φ i t).aestronglyMeasurable
  · filter_upwards [hB] with i hi
    refine Eventually.of_forall fun t ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have h1 : (-(z * (t : ℂ))).re = -z.re * t := by simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hi t) (Real.exp_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {V : UnitaryFlow E}

/-- Unit vectors with almost the energy `e`, for a point `e` of the spectrum. -/
theorem exists_unit_of_mem_spectrumSet {e : ℝ} (he : (e : ℂ) ∈ spectrumSet V.generator) {ε : ℝ}
    (hε : 0 < ε) : ∃ x y, (x, y) ∈ V.generator.graph ∧ ‖x‖ = 1 ∧ ‖y - (e : ℂ) • x‖ ≤ ε := by
  obtain ⟨u, w, huw, hlt⟩ : ∃ u w, (u, w) ∈ V.generator.graph ∧
      ‖w - (e : ℂ) • u‖ < ε * ‖u‖ := by
    by_contra! hcon
    refine notMem_spectrumSet_of_le V.isSelfAdjoint_generator hε hcon ?_ he
    simpa only [Complex.conj_ofReal] using hcon
  have hu : 0 < ‖u‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
    rw [← h0, mul_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  have hn : ‖((‖u‖⁻¹ : ℝ) : ℂ)‖ = ‖u‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ((‖u‖⁻¹ : ℝ) : ℂ) • w, V.generator.graph.smul_mem _ huw, ?_, ?_⟩
  · rw [norm_smul, hn, inv_mul_cancel₀ hu.ne']
  · rw [smul_comm (e : ℂ), ← smul_sub, norm_smul, hn, inv_mul_le_iff₀ hu]
    linarith

omit [CompleteSpace E] in
/-- The matrix elements of such vectors: `|⟪x, V t x⟫ - e^{-iet}| ≤ ε |t|`. -/
theorem norm_inner_sub_exp_le {e ε : ℝ} {x y : E} (hxy : (x, y) ∈ V.generator.graph)
    (hx : ‖x‖ = 1) (h : ‖y - (e : ℂ) • x‖ ≤ ε) (t : ℝ) :
    ‖⟪x, V t x⟫_ℂ - Complex.exp (((-(e * t) : ℝ) : ℂ) * Complex.I)‖ ≤ ε * |t| := by
  set c := Complex.exp (((-(e * t) : ℝ) : ℂ) * Complex.I) with hc
  have h1 := mem_generator_graph_rotate (V := V) e hxy
  have h2 := norm_apply_sub_apply_le ((V.rotate e).mem_graph_generator.1 h1) 0 t
  rw [UnitaryFlow.map_zero, norm_smul, norm_neg, Complex.norm_I, one_mul, sub_zero] at h2
  have hcc : c * Complex.exp (((e * t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [hc, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have h3 : V t x - c • x = c • ((V.rotate e) t x - x) := by
    rw [UnitaryFlow.rotate_apply, smul_sub, smul_smul, hcc, one_smul]
  have h4 : ⟪x, V t x⟫_ℂ - c = ⟪x, V t x - c • x⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
    simp
  rw [h4]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hx, one_mul, h3, norm_smul, hc, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact h2.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

/-- If `λ` is not in the spectrum, the Laplace transform of `⟪ψ, V t ψ⟫` at `δ - iλ` is smaller than
its largest possible value `‖ψ‖² / δ`. -/
theorem exists_integral_le_of_notMem {lam : ℝ} (h : (lam : ℂ) ∉ spectrumSet V.generator) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : E, δ * ‖∫ t in Ioi (0 : ℝ),
      Complex.exp (-((δ - Complex.I * lam : ℂ) * t)) * ⟪ψ, V t ψ⟫_ℂ‖ ≤ 3 / 4 * ‖ψ‖ ^ 2 := by
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ u w, (u, w) ∈ V.generator.graph →
      δ * ‖u‖ ≤ ‖w - (lam : ℂ) • u‖ := by
    by_contra! hcon
    refine h (mem_spectrumSet_of_approx V.isSelfAdjoint_generator.isClosed fun ε hε ↦ ?_)
    obtain ⟨u, w, huw, h1⟩ := hcon ε hε
    refine ⟨u, w, huw, fun h0 ↦ ?_, h1.le⟩
    rw [h0, norm_zero, mul_zero] at h1
    exact absurd h1 (not_lt.2 (norm_nonneg _))
  refine ⟨δ, hδ, fun ψ ↦ ?_⟩
  have hz : 0 < (δ - Complex.I * lam : ℂ).re := by rwa [re_sub_I_mul]
  rw [← inner_laplace hz]
  have h1 := Preserves.mul_norm_laplace_sq_le (V := V) (K := ⊤) (fun _ _ _ ↦ Submodule.mem_top)
    isClosed_univ hδ.le hδ (fun u w huw _ ↦ hδ' u w huw) (x := ψ) Submodule.mem_top
  have h2 := norm_inner_le_norm (𝕜 := ℂ) ψ (V.laplace (δ - Complex.I * lam) ψ)
  have h3 : δ * ‖V.laplace (δ - Complex.I * lam) ψ‖ ≤ 3 / 4 * ‖ψ‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg ‖ψ‖]
  calc _ ≤ δ * (‖ψ‖ * ‖V.laplace (δ - Complex.I * lam) ψ‖) := by gcongr
    _ = ‖ψ‖ * (δ * ‖V.laplace (δ - Complex.I * lam) ψ‖) := by ring
    _ ≤ ‖ψ‖ * (3 / 4 * ‖ψ‖) := by gcongr
    _ = _ := by ring

omit [CompleteSpace E] in
theorem norm_inner_apply_le (V : UnitaryFlow E) (x : E) (t : ℝ) : ‖⟪x, V t x⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) x (V t x)
  rwa [(V t).norm_map, ← sq] at h

omit [CompleteSpace E] in
theorem norm_inner_zero_apply (V : UnitaryFlow E) (x : E) : ‖⟪x, V 0 x⟫_ℂ‖ = ‖x‖ ^ 2 := by
  rw [UnitaryFlow.map_zero, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

/-- **Sums of energies.** Let `V₁`, `V₂` and `V` be unitary groups with the generators `H₁`, `H₂`
and `H`. If for `x₁` and `x₂` in dense sets the function `⟪x₁, V₁ t x₁⟫ ⟪x₂, V₂ t x₂⟫` is a limit of
matrix elements `⟪ψ_i, V t ψ_i⟫`, then `E₁ + E₂` is in the spectrum of `H` for all `E₁` in the
spectrum of `H₁` and `E₂` in the spectrum of `H₂`. -/
theorem add_mem_spectrumSet {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {V₁ : UnitaryFlow E₁} {V₂ : UnitaryFlow E₂} {I : Type*} {l : Filter I} [l.NeBot]
    [l.IsCountablyGenerated] {S₁ : Set E₁} {S₂ : Set E₂} (hS₁ : Dense S₁) (hS₂ : Dense S₂)
    (h : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, ∃ ψ : I → E, ∀ t, Tendsto (fun i ↦ ⟪ψ i, V t (ψ i)⟫_ℂ) l
      (𝓝 (⟪x₁, V₁ t x₁⟫_ℂ * ⟪x₂, V₂ t x₂⟫_ℂ))) {e₁ e₂ : ℝ}
    (he₁ : (e₁ : ℂ) ∈ spectrumSet V₁.generator) (he₂ : (e₂ : ℂ) ∈ spectrumSet V₂.generator) :
    ((e₁ + e₂ : ℝ) : ℂ) ∈ spectrumSet V.generator := by
  by_contra hcon
  obtain ⟨δ, hδ, hle⟩ := exists_integral_le_of_notMem hcon
  set z : ℂ := δ - Complex.I * (e₁ + e₂ : ℝ) with hzd
  have hz : 0 < z.re := by rwa [hzd, re_sub_I_mul]
  -- the bound for the product of two vectors of the dense sets
  have h1 : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, δ * ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) *
      (⟪x₁, V₁ t x₁⟫_ℂ * ⟪x₂, V₂ t x₂⟫_ℂ)‖ ≤ 3 / 4 * (‖x₁‖ ^ 2 * ‖x₂‖ ^ 2) := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨ψ, hψ⟩ := h x₁ hx₁ x₂ hx₂
    have h2 : Tendsto (fun i ↦ ‖ψ i‖ ^ 2) l (𝓝 (‖x₁‖ ^ 2 * ‖x₂‖ ^ 2)) := by
      have h3 := (hψ 0).norm
      simpa only [norm_mul, norm_inner_zero_apply] using h3
    refine le_of_tendsto_of_tendsto ((tendsto_integral_exp_mul hz
      (B := ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2 + 1) (fun i ↦ continuous_const.inner (V.continuous (ψ i)))
        ?_ hψ).norm.const_mul δ)
      (h2.const_mul (3 / 4)) (Eventually.of_forall fun i ↦ hle (ψ i))
    filter_upwards [h2.eventually_le_const (lt_add_one _)] with i hi t
    exact (norm_inner_apply_le V (ψ i) t).trans hi
  -- the bound for all vectors
  have h2 : ∀ x₁ x₂, δ * ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) *
      (⟪x₁, V₁ t x₁⟫_ℂ * ⟪x₂, V₂ t x₂⟫_ℂ)‖ ≤ 3 / 4 * (‖x₁‖ ^ 2 * ‖x₂‖ ^ 2) := fun x₁ x₂ ↦ by
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_seq_limit.1 (hS₁ x₁)
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff_seq_limit.1 (hS₂ x₂)
    have h3 : Tendsto (fun n ↦ ‖u n‖ ^ 2 * ‖v n‖ ^ 2) atTop (𝓝 (‖x₁‖ ^ 2 * ‖x₂‖ ^ 2)) :=
      (hu'.norm.pow 2).mul (hv'.norm.pow 2)
    refine le_of_tendsto_of_tendsto ((tendsto_integral_exp_mul hz
      (φ := fun n t ↦ ⟪u n, V₁ t (u n)⟫_ℂ * ⟪v n, V₂ t (v n)⟫_ℂ) (B := ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2 + 1)
      (fun n ↦ (continuous_const.inner (V₁.continuous _)).mul
        (continuous_const.inner (V₂.continuous _))) ?_ fun t ↦ ?_).norm.const_mul δ)
      (h3.const_mul (3 / 4)) (Eventually.of_forall fun n ↦ h1 _ (hu n) _ (hv n))
    · filter_upwards [h3.eventually_le_const (lt_add_one _)] with n hn t
      rw [norm_mul]
      exact (mul_le_mul (norm_inner_apply_le V₁ _ t) (norm_inner_apply_le V₂ _ t) (norm_nonneg _)
        (by positivity)).trans hn
    · exact (hu'.inner (((V₁ t).continuous.tendsto x₁).comp hu')).mul
        (hv'.inner (((V₂ t).continuous.tendsto x₂).comp hv'))
  -- vectors with almost the energies `e₁` and `e₂`
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  choose x x' hx hx1 hx2 using fun n ↦ exists_unit_of_mem_spectrumSet he₁ (hε n)
  choose y y' hy hy1 hy2 using fun n ↦ exists_unit_of_mem_spectrumSet he₂ (hε n)
  have hlim : ∀ {φ : ℕ → ℂ} {c : ℂ} {t : ℝ}, (∀ n, ‖φ n - c‖ ≤ 1 / ((n : ℝ) + 1) * |t|) →
      Tendsto φ atTop (𝓝 c) := fun {φ c t} hφ ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hφ ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const |t|
  have h3 := (tendsto_integral_exp_mul hz (l := atTop) (B := 1)
    (φ := fun n t ↦ ⟪x n, V₁ t (x n)⟫_ℂ * ⟪y n, V₂ t (y n)⟫_ℂ)
    (fun n ↦ (continuous_const.inner (V₁.continuous _)).mul
      (continuous_const.inner (V₂.continuous _))) (Eventually.of_forall fun n t ↦ by
        rw [norm_mul]
        refine (mul_le_mul (b := 1) (d := 1) ?_ ?_ (norm_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
        · simpa [hx1 n] using norm_inner_apply_le V₁ (x n) t
        · simpa [hy1 n] using norm_inner_apply_le V₂ (y n) t) fun t ↦
      (hlim fun n ↦ norm_inner_sub_exp_le (hx n) (hx1 n) (hx2 n) t).mul
        (hlim fun n ↦ norm_inner_sub_exp_le (hy n) (hy1 n) (hy2 n) t)).norm.const_mul δ
  have h4 := le_of_tendsto' h3 fun n ↦ (h2 (x n) (y n)).trans_eq (by rw [hx1, hy1])
  have h5 : ∀ t : ℝ, Complex.exp (-(z * t)) * (Complex.exp (((-(e₁ * t) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(e₂ * t) : ℝ) : ℂ) * Complex.I)) = ((Real.exp (-δ * t) : ℝ) : ℂ) := fun t ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    rw [hzd]
    push_cast
    ring
  simp only [h5] at h4
  have h6 : ∫ t in Ioi (0 : ℝ), ((Real.exp (-δ * t) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-δ * t) : ℝ) : ℂ) := integral_ofReal
  rw [h6, integral_exp_mul_Ioi (neg_lt_zero.2 hδ), mul_zero, Real.exp_zero,
    neg_div_neg_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_one_div_cancel hδ.ne'] at h4
  norm_num at h4

end UnitaryFlow

/-! ### The state -/

/-- A bounded family of vectors has a weak limit along every ultrafilter. -/
theorem exists_weak_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {I : Type*} (l : Ultrafilter I) {v : I → E} {C : ℝ} (hv : ∀ i, ‖v i‖ ≤ C) :
    ∃ y, ∀ x, Tendsto (fun i ↦ ⟪v i, x⟫_ℂ) l (𝓝 ⟪y, x⟫_ℂ) := by
  obtain ⟨φ, -, hφ⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := E) 0 C).ultrafilter_le_nhds
    (l.map fun i ↦ StrongDual.toWeakDual (innerSL ℂ (v i))) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      refine Eventually.of_forall fun i ↦ ?_
      simpa [innerSL_apply_norm] using hv i)
  refine ⟨(InnerProductSpace.toDual ℂ E).symm (WeakDual.toStrongDual φ), fun x ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.continuous_eval continuous_id x).tendsto φ).comp hφ

/-- It suffices to know the decay of the commutators on a dense set. -/
theorem tendsto_commutator_of_dense {A : Type*} [CStarAlgebra A] {I : Type*} {l : Filter I}
    {α : I → A →⋆ₐ[ℂ] A} {S : Set A} (hS : Dense S)
    (h : ∀ X ∈ S, ∀ Y ∈ S, Tendsto (fun i ↦ ‖α i X * Y - Y * α i X‖) l (𝓝 0)) (X Y : A) :
    Tendsto (fun i ↦ ‖α i X * Y - Y * α i X‖) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 2 * δ * (‖X‖ + ‖Y‖ + 1) ≤ ε / 2 := by
    refine ⟨min 1 (ε / (4 * (‖X‖ + ‖Y‖ + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 := min_le_right 1 (ε / (4 * (‖X‖ + ‖Y‖ + 1)))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨X', hX', hX⟩ := Metric.mem_closure_iff.1 (hS X) δ hδ
  obtain ⟨Y', hY', hY⟩ := Metric.mem_closure_iff.1 (hS Y) δ hδ
  rw [dist_eq_norm] at hX hY
  filter_upwards [(h X' hX' Y' hY').eventually_lt_const (half_pos hε)] with i hi
  have hα : ∀ Z, ‖α i Z‖ ≤ ‖Z‖ := fun Z ↦ NonUnitalStarAlgHom.norm_apply_le (α i) Z
  have hX'n : ‖X'‖ ≤ ‖X‖ + 1 := by
    have := norm_sub_norm_le X' X
    rw [norm_sub_rev] at this
    linarith
  have h1 : α i X * Y - Y * α i X = (α i X' * Y' - Y' * α i X') +
      (α i (X - X') * Y - Y * α i (X - X')) + (α i X' * (Y - Y') - (Y - Y') * α i X') := by
    rw [map_sub]
    noncomm_ring
  have h2 : ∀ a b : A, ‖a * b - b * a‖ ≤ 2 * (‖a‖ * ‖b‖) := fun a b ↦ by
    have := norm_sub_le (a * b) (b * a)
    have := norm_mul_le a b
    have := norm_mul_le b a
    linarith [mul_comm ‖a‖ ‖b‖]
  have h3 := h2 (α i (X - X')) Y
  have h4 := h2 (α i X') (Y - Y')
  have h5 : ‖α i (X - X')‖ * ‖Y‖ ≤ δ * ‖Y‖ :=
    mul_le_mul_of_nonneg_right ((hα _).trans hX.le) (norm_nonneg _)
  have h6 : ‖α i X'‖ * ‖Y - Y'‖ ≤ (‖X‖ + 1) * δ :=
    mul_le_mul ((hα _).trans hX'n) hY.le (norm_nonneg _) (by positivity)
  rw [Real.dist_0_eq_abs, abs_norm, h1]
  have h7 := norm_add₃_le (a := α i X' * Y' - Y' * α i X')
    (b := α i (X - X') * Y - Y * α i (X - X')) (c := α i X' * (Y - Y') - (Y - Y') * α i X')
  linarith

namespace IsStateFlow

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {ω : A →ₚ[ℂ] ℂ}
  {τ : ℝ → A →⋆ₐ[ℂ] A} (h : IsStateFlow ω fun t ↦ (τ t).toAlgHom.toLinearMap) (hω : ω 1 = 1)
  {m : ℝ} (hgap : IsGappedOperator h.unitaryFlow.generator 0 m) {I : Type*} {l : Filter I}
  {α : I → A →⋆ₐ[ℂ] A} (hα : ∀ i X, ω (α i X) = ω X)
  (hcomm : ∀ X Y, Tendsto (fun i ↦ ‖α i X * Y - Y * α i X‖) l (𝓝 0))

include hcomm in
theorem tendsto_apply_commutator (X Y : A) :
    Tendsto (fun i ↦ ω (α i X * Y - Y * α i X)) l (𝓝 0) := by
  have h1 := ((map_continuous ω).tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.2 (hcomm X Y))
  rwa [map_zero] at h1

include h hω hgap hα hcomm in
/-- **Clustering**: `ω(Y α_i(X)) → ω(Y) ω(X)`. -/
theorem tendsto_cluster (X Y : A) :
    Tendsto (fun i ↦ ω (Y * α i X)) l (𝓝 (ω Y * ω X)) := by
  have hcomm' := tendsto_apply_commutator (ω := ω) hcomm
  refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu ↦ ?_
  have hnorm : ∀ i X, ‖gnsVector ω (α i X)‖ = ‖gnsVector ω X‖ := fun i X ↦ by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_gnsVector,
      inner_gnsVector, ← map_star, ← map_mul, hα]
  obtain ⟨y, hy⟩ := exists_weak_limit u (v := fun i ↦ gnsVector ω (α i (star X)))
    fun i ↦ (hnorm i _).le
  obtain ⟨y', hy'⟩ := exists_weak_limit u (v := fun i ↦ gnsVector ω (α i X)) fun i ↦ (hnorm i _).le
  have h1 : ∀ Z, Tendsto (fun i ↦ ω (α i X * Z)) u (𝓝 ⟪y, gnsVector ω Z⟫_ℂ) := fun Z ↦ by
    refine (hy (gnsVector ω Z)).congr fun i ↦ ?_
    rw [inner_gnsVector, map_star, star_star]
  have h2 : ∀ Z, Tendsto (fun i ↦ ω (Z * α i X)) u (𝓝 ⟪gnsVector ω (star Z), y'⟫_ℂ) := fun Z ↦ by
    have h3 := (Complex.continuous_conj.tendsto _).comp (hy' (gnsVector ω (star Z)))
    rw [inner_conj_symm] at h3
    refine h3.congr fun i ↦ ?_
    rw [Function.comp_apply, inner_conj_symm, inner_gnsVector, star_star]
  have h3 : ∀ Z, ⟪y, gnsVector ω Z⟫_ℂ = ⟪gnsVector ω (star Z), y'⟫_ℂ := fun Z ↦ by
    refine tendsto_nhds_unique (h1 Z) ?_
    have h4 := (h2 Z).add ((hcomm' X Z).mono_left hu)
    rw [add_zero] at h4
    refine h4.congr fun i ↦ ?_
    rw [map_sub]
    ring
  have hV : ∀ t, h.unitaryFlow t (gnsVector ω 1) = gnsVector ω 1 := fun t ↦ by
    rw [h.unitaryFlow_gnsVector]
    exact congrArg _ (map_one (τ (-t)))
  have h4 := hgap.inner_eq_of_two_sided (norm_gnsVector_one ω hω) hV (x := gnsVector ω Y)
    (x' := gnsVector ω (star Y)) (y := y) (y' := y') fun t ↦ by
      rw [h.unitaryFlow_gnsVector, h.unitaryFlow_gnsVector, h3]
      exact congrArg (fun Z ↦ ⟪gnsVector ω Z, y'⟫_ℂ) (map_star (τ (-t)) Y).symm
  have h5 : ⟪y, gnsVector ω 1⟫_ℂ = ω X := by
    refine tendsto_nhds_unique (h1 1) (tendsto_const_nhds.congr fun i ↦ ?_)
    rw [mul_one, hα]
  have h6 : ⟪gnsVector ω 1, gnsVector ω Y⟫_ℂ = ω Y := by rw [inner_gnsVector, star_one, one_mul]
  rw [h5, h6, h3, mul_comm] at h4
  exact h4 ▸ h2 Y

include h hω hgap hα hcomm in
/-- **Two excitations that are moved apart evolve independently.** -/
theorem tendsto_inner_mul (hατ : ∀ i t X, α i (τ t X) = τ t (α i X)) (X₁ X₂ X₁' X₂' : A) (t : ℝ) :
    Tendsto (fun i ↦ ⟪gnsVector ω (X₁ * α i X₂),
        h.unitaryFlow t (gnsVector ω (X₁' * α i X₂'))⟫_ℂ) l
      (𝓝 (⟪gnsVector ω X₁, h.unitaryFlow t (gnsVector ω X₁')⟫_ℂ *
        ⟪gnsVector ω X₂, h.unitaryFlow t (gnsVector ω X₂')⟫_ℂ)) := by
  set C := star X₁ * τ (-t) X₁' with hC
  set D := τ (-t) X₂' with hD
  have hflow : ∀ X, h.unitaryFlow t (gnsVector ω X) = gnsVector ω (τ (-t) X) :=
    fun X ↦ h.unitaryFlow_gnsVector t X
  have h1 : Tendsto (fun i ↦ ω (star (α i X₂) * (α i D * C - C * α i D))) l (𝓝 0) := by
    have h2 : Tendsto (fun i ↦ star (α i X₂) * (α i D * C - C * α i D)) l (𝓝 0) := by
      refine squeeze_zero_norm (fun i ↦ ?_)
        (by simpa using (hcomm D C).const_mul ‖X₂‖)
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_star]
      exact NonUnitalStarAlgHom.norm_apply_le (α i) X₂
    have h3 := ((map_continuous ω).tendsto 0).comp h2
    rwa [map_zero] at h3
  have h2 := ((tendsto_cluster h hω hgap hα hcomm (star X₂ * D) C).add
    (tendsto_apply_commutator (ω := ω) hcomm (star X₂ * D) C)).sub h1
  rw [hflow, hflow, inner_gnsVector, inner_gnsVector]
  rw [add_zero, sub_zero] at h2
  refine h2.congr fun i ↦ ?_
  rw [hflow, inner_gnsVector, ← map_add, ← map_sub]
  congr 1
  rw [map_mul (τ (-t)), ← hατ, star_mul, map_mul (α i), map_star (α i), ← hD, hC]
  noncomm_ring

include h hω hgap hα hcomm in
/-- **The spectrum in a sector is closed under addition.** Let `𝔅` be a set of elements of the
algebra that contains the products `X α_i(Y)` of its elements, and let the vectors `X Ω` with `X`
in `𝔅` be dense in a closed subspace `K` that the dynamics preserves. -/
theorem add_mem_spectrumSet_restrict [l.NeBot] [l.IsCountablyGenerated]
    (hατ : ∀ i t X, α i (τ t X) = τ t (α i X)) {K : Submodule ℂ ω.GNS} [CompleteSpace K]
    (hK : h.unitaryFlow.Preserves K) {𝔅 : Set A} (h𝔅 : ∀ i, ∀ X ∈ 𝔅, ∀ Y ∈ 𝔅, X * α i Y ∈ 𝔅)
    (h𝔅K : ∀ X ∈ 𝔅, gnsVector ω X ∈ K) (hd : (K : Set ω.GNS) ⊆ closure (gnsVector ω '' 𝔅))
    {e₁ e₂ : ℝ} (he₁ : (e₁ : ℂ) ∈ spectrumSet (h.unitaryFlow.restrict hK).generator)
    (he₂ : (e₂ : ℂ) ∈ spectrumSet (h.unitaryFlow.restrict hK).generator) :
    ((e₁ + e₂ : ℝ) : ℂ) ∈ spectrumSet (h.unitaryFlow.restrict hK).generator := by
  have hS : Dense {x : K | ∃ X ∈ 𝔅, gnsVector ω X = x} := fun x ↦ by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    refine closure_mono ?_ (hd x.property)
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨⟨_, h𝔅K X hX⟩, ⟨X, hX, rfl⟩, rfl⟩
  refine UnitaryFlow.add_mem_spectrumSet (l := l) hS hS ?_ he₁ he₂
  rintro x₁ ⟨X₁, hX₁, h1⟩ x₂ ⟨X₂, hX₂, h2⟩
  refine ⟨fun i ↦ ⟨_, h𝔅K _ (h𝔅 i X₁ hX₁ X₂ hX₂)⟩, fun t ↦ ?_⟩
  have h3 := tendsto_inner_mul h hω hgap hα hcomm hατ X₁ X₂ X₁ X₂ t
  rw [h1, h2] at h3
  exact h3

include h hω hgap hα hcomm in
/-- **The spectrum is closed under addition**: if `E₁` and `E₂` are in the spectrum of the generator
of the dynamics, then so is `E₁ + E₂`. -/
theorem add_mem_spectrumSet [l.NeBot] [l.IsCountablyGenerated]
    (hατ : ∀ i t X, α i (τ t X) = τ t (α i X)) {e₁ e₂ : ℝ}
    (he₁ : (e₁ : ℂ) ∈ spectrumSet h.unitaryFlow.generator)
    (he₂ : (e₂ : ℂ) ∈ spectrumSet h.unitaryFlow.generator) :
    ((e₁ + e₂ : ℝ) : ℂ) ∈ spectrumSet h.unitaryFlow.generator := by
  refine UnitaryFlow.add_mem_spectrumSet (l := l) (denseRange_gnsVector ω) (denseRange_gnsVector ω)
    ?_ he₁ he₂
  rintro _ ⟨X₁, rfl⟩ _ ⟨X₂, rfl⟩
  exact ⟨fun i ↦ gnsVector ω (X₁ * α i X₂), tendsto_inner_mul h hω hgap hα hcomm hατ X₁ X₂ X₁ X₂⟩

include h hω hgap hα hcomm in
/-- **Every finite sum of points of the spectrum is in the spectrum.** -/
theorem sum_mem_spectrumSet [l.NeBot] [l.IsCountablyGenerated]
    (hατ : ∀ i t X, α i (τ t X) = τ t (α i X)) {ι : Type*} (s : Finset ι) {e : ι → ℝ}
    (he : ∀ j ∈ s, (e j : ℂ) ∈ spectrumSet h.unitaryFlow.generator) :
    ((∑ j ∈ s, e j : ℝ) : ℂ) ∈ spectrumSet h.unitaryFlow.generator := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hgap.mem_spectrumSet
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact add_mem_spectrumSet h hω hgap hα hcomm hατ (he j (Finset.mem_insert_self j s))
      (ih fun k hk ↦ he k (Finset.mem_insert_of_mem hk))

end IsStateFlow

end ManyBody

end

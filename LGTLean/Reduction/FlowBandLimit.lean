/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VacuumLimitSpectrum
import LGTLean.Reduction.AsymptoticBand

/-!
# The projection on an isolated band in a limit of unitary groups

Let `v_i X` be vectors of finite systems with the unitary groups `N_i(t)`, and `u X` vectors with
dense span in the Hilbert space of a limit with the unitary group `V(t)`, such that all
`⟨v_i X, N_i(t) v_i Y⟩` converge to `⟨u X, V(t) u Y⟩` (`LGT.FlowConverges`). Let the generator of
`N_i` have a part of its spectrum close to a number `λ`, with the spectral subspace `W_i`, and let
the parts of the `v_i X` orthogonal to `W_i` lie in subspaces `W'_i` on which the generator keeps a
distance from `λ`.

`LGT.FlowConverges.exists_projection`: **there is a projection `P` in the limit** that commutes with
`V(t)`, with the scalar products `⟨P u X, P u Y⟩ = lim ⟨P_i v_i X, P_i v_i Y⟩`. A distance of a real
number to the spectrum on the `W_i`, or on the `W'_i`, is one on the range of `P`, or on its kernel.

*Proof.* The `P_i` are uniform limits of the same polynomials in the resolvents
(`LGT.norm_smoothStep_sub_le`), and the matrix elements of products of resolvents converge, as they
are integrals of those of the groups. It is not assumed that the vectors `u X` are a core for the
generator, as in `LGT.IsBandApproximation`.
-/

open Filter MeasureTheory Set Topology ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {I 𝒜 E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {l : Filter I}
  {v : I → 𝒜 → E} {u : 𝒜 → K} {N : I → UnitaryFlow E} {V : UnitaryFlow K}

/-- **The convergence of unitary groups on given vectors.** -/
def FlowConverges (l : Filter I) (v : I → 𝒜 → E) (u : 𝒜 → K) (N : I → UnitaryFlow E)
    (V : UnitaryFlow K) : Prop :=
  ∀ X Y t, Tendsto (fun i ↦ ⟪v i X, N i t (v i Y)⟫_ℂ) l (𝓝 ⟪u X, V t (u Y)⟫_ℂ)

/-- Bounded vectors `x_i` whose scalar products with all `v_i X`, at all times, converge. -/
def TendstoWeakly (l : Filter I) (v : I → 𝒜 → E) (u : 𝒜 → K) (N : I → UnitaryFlow E)
    (V : UnitaryFlow K) (x : I → E) (x' : K) : Prop :=
  (∃ C, ∀ᶠ i in l, ‖x i‖ ≤ C) ∧
    ∀ X t, Tendsto (fun i ↦ ⟪v i X, N i t (x i)⟫_ℂ) l (𝓝 ⟪u X, V t x'⟫_ℂ)

namespace FlowConverges

variable (h : FlowConverges l v u N V)
include h

omit [CompleteSpace E] [CompleteSpace K] in
theorem tendsto_norm (X : 𝒜) : Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖) := by
  have h1 := (Complex.continuous_re.tendsto _).comp (h X X 0)
  simp only [UnitaryFlow.map_zero, Function.comp_def] at h1
  rw [show (⟪u X, u X⟫_ℂ).re = ‖u X‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at h1
  have h3 := (h1.congr fun i ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (v i X)).sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h3

omit [CompleteSpace E] [CompleteSpace K] in
theorem exists_norm_le (X : 𝒜) : ∃ C, 0 ≤ C ∧ ∀ᶠ i in l, ‖v i X‖ ≤ C :=
  ⟨‖u X‖ + 1, by positivity, (h.tendsto_norm X).eventually_le_const (lt_add_one _)⟩

omit [CompleteSpace E] [CompleteSpace K] in
theorem tendstoWeakly (Y : 𝒜) : TendstoWeakly l v u N V (fun i ↦ v i Y) (u Y) :=
  ⟨⟨_, (h.exists_norm_le Y).choose_spec.2⟩, fun X t ↦ h X Y t⟩

end FlowConverges

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : UnitaryFlow F)

theorem inner_flow_flow (a b : F) (s t : ℝ) :
    ⟪a, U s (U t b)⟫_ℂ = starRingEnd ℂ ⟪b, U (-(s + t)) a⟫_ℂ := by
  rw [← U.map_add, inner_conj_symm, UnitaryFlow.inner_apply_left, neg_neg]

theorem inner_flow_laplace [CompleteSpace F] {z : ℂ} (hz : 0 < z.re) (t : ℝ) (a b : F) :
    ⟪a, U t (U.laplace z b)⟫_ℂ =
      ∫ s in Ioi (0 : ℝ), Complex.exp (-(z * s)) * ⟪a, U (t + s) b⟫_ℂ := by
  have h1 : ⟪a, U t (U.laplace z b)⟫_ℂ = ⟪U (-t) a, U.laplace z b⟫_ℂ := by
    rw [UnitaryFlow.inner_apply_left, neg_neg]
  rw [h1, UnitaryFlow.inner_laplace hz]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  rw [UnitaryFlow.inner_apply_left, neg_neg, ← U.map_add]

end Inner

namespace TendstoWeakly

variable {x y : I → E} {x' y' : K}

omit [CompleteSpace E] [CompleteSpace K] in
theorem add (hx : TendstoWeakly l v u N V x x') (hy : TendstoWeakly l v u N V y y') :
    TendstoWeakly l v u N V (fun i ↦ x i + y i) (x' + y') := by
  obtain ⟨⟨C, hC⟩, hx⟩ := hx
  obtain ⟨⟨C', hC'⟩, hy⟩ := hy
  refine ⟨⟨C + C', (hC.and hC').mono fun i hi ↦ (norm_add_le _ _).trans (add_le_add hi.1 hi.2)⟩,
    fun X t ↦ ?_⟩
  simp only [map_add, inner_add_right]
  exact (hx X t).add (hy X t)

omit [CompleteSpace E] [CompleteSpace K] in
theorem smul (hx : TendstoWeakly l v u N V x x') (c : ℂ) :
    TendstoWeakly l v u N V (fun i ↦ c • x i) (c • x') := by
  obtain ⟨⟨C, hC⟩, hx⟩ := hx
  refine ⟨⟨‖c‖ * C, hC.mono fun i hi ↦ ?_⟩, fun X t ↦ ?_⟩
  · rw [norm_smul]
    gcongr
  simp only [map_smul, inner_smul_right]
  exact (hx X t).const_mul c

omit [CompleteSpace E] [CompleteSpace K] in
theorem sub (hx : TendstoWeakly l v u N V x x') (hy : TendstoWeakly l v u N V y y') :
    TendstoWeakly l v u N V (fun i ↦ x i - y i) (x' - y') := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using hx.add (hy.smul (-1))

variable [l.IsCountablyGenerated] (h : FlowConverges l v u N V)
include h

/-- The scalar products with the vectors at other times. -/
theorem tendsto_inner_laplace (hx : TendstoWeakly l v u N V x x') {z : ℂ} (hz : 0 < z.re) (X : 𝒜)
    (t : ℝ) : Tendsto (fun i ↦ ⟪x i, (N i).laplace z (N i t (v i X))⟫_ℂ) l
      (𝓝 ⟪x', V.laplace z (V t (u X))⟫_ℂ) := by
  obtain ⟨⟨C, hC⟩, hx⟩ := hx
  obtain ⟨C', hC'0, hC'⟩ := h.exists_norm_le X
  simp only [UnitaryFlow.inner_laplace hz]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ Real.exp (-z.re * s) * (C * C')) (.of_forall fun i ↦ ?_) ?_ ?_
    (.of_forall fun s ↦ ?_)
  · exact Continuous.aestronglyMeasurable (.mul (by fun_prop)
      (continuous_const.inner ((N i).continuous _)))
  · filter_upwards [hC, hC'] with i hi hi'
    refine .of_forall fun s ↦ ?_
    rw [norm_mul, Complex.norm_exp, show (-(z * s) : ℂ).re = -z.re * s by simp]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (Real.exp_nonneg _)
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    exact mul_le_mul hi hi' (norm_nonneg _) ((norm_nonneg _).trans hi)
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hz) 0).mul_const _
  · refine Tendsto.const_mul _ ?_
    rw [inner_flow_flow V]
    refine Tendsto.congr (fun i ↦ (inner_flow_flow (N i) _ _ _ _).symm) ?_
    exact (Complex.continuous_conj.tendsto _).comp (hx X (-(s + t)))

/-- **The resolvents preserve the weak convergence.** -/
theorem laplace (hx : TendstoWeakly l v u N V x x') {z : ℂ} (hz : 0 < z.re) :
    TendstoWeakly l v u N V (fun i ↦ (N i).laplace z (x i)) (V.laplace z x') := by
  obtain ⟨⟨C, hC⟩, hx⟩ := hx
  refine ⟨⟨z.re⁻¹ * C, hC.mono fun i hi ↦ ?_⟩, fun X t ↦ ?_⟩
  · rw [inv_mul_eq_div, le_div_iff₀ hz, mul_comm]
    exact (UnitaryFlow.norm_laplace_le hz _).trans hi
  obtain ⟨C', hC'0, hC'⟩ := h.exists_norm_le X
  simp only [inner_flow_laplace _ hz]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ Real.exp (-z.re * s) * (C' * C)) (.of_forall fun i ↦ ?_) ?_ ?_
    (.of_forall fun s ↦ (hx X (t + s)).const_mul _)
  · exact Continuous.aestronglyMeasurable (.mul (by fun_prop)
      (continuous_const.inner (((N i).continuous _).comp (by fun_prop))))
  · filter_upwards [hC, hC'] with i hi hi'
    refine .of_forall fun s ↦ ?_
    rw [norm_mul, Complex.norm_exp, show (-(z * s) : ℂ).re = -z.re * s by simp]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (Real.exp_nonneg _)
    rw [LinearIsometry.norm_map]
    exact mul_le_mul hi' hi (norm_nonneg _) hC'0
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hz) 0).mul_const _

end TendstoWeakly

/-! ### The bump function of the generator -/

section Bump

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (U : UnitaryFlow F) (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ)

/-- The operator `ρ² ((A - λ)² + ρ²)⁻¹` for the generator `A` of a unitary group. -/
def flowBump : F →L[ℂ] F :=
  resolventBump (U.rotate lam).isSelfAdjoint_generator hρ.ne'

/-- The resolvent as an integral of the group. -/
theorem resolventI_neg_eq_laplace (x : F) :
    (U.rotate lam).isSelfAdjoint_generator.resolventI (neg_ne_zero.2 hρ.ne') x =
      Complex.I • U.laplace (ρ - Complex.I * lam) x := by
  have hz : 0 < (ρ - Complex.I * lam : ℂ).re := by rwa [UnitaryFlow.re_sub_I_mul]
  have h1 := UnitaryFlow.mem_generator_graph_rotate (V := U) lam
    (UnitaryFlow.laplace_mem_graph (V := U) hz x)
  have h2 := (U.rotate lam).isSelfAdjoint_generator.resolventI_apply_add
    (neg_ne_zero.2 hρ.ne') h1
  have h3 : Complex.I • ((ρ - Complex.I * lam : ℂ) • U.laplace (ρ - Complex.I * lam) x - x) -
      (lam : ℂ) • U.laplace (ρ - Complex.I * lam) x + (((-ρ : ℝ) : ℂ) * Complex.I) •
        U.laplace (ρ - Complex.I * lam) x = -Complex.I • x := by
    have h4 : Complex.I * (ρ - Complex.I * lam) - lam + ((-ρ : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      linear_combination (-(lam : ℂ)) * Complex.I_mul_I
    rw [smul_sub, smul_smul, neg_smul]
    have h5 : ∀ w : F, (Complex.I * (ρ - Complex.I * lam)) • w - Complex.I • x - (lam : ℂ) • w +
        (((-ρ : ℝ) : ℂ) * Complex.I) • w = (Complex.I * (ρ - Complex.I * lam) - lam +
          ((-ρ : ℝ) : ℂ) * Complex.I) • w - Complex.I • x := fun w ↦ by module
    rw [h5, h4, zero_smul, zero_sub]
  rw [h3, map_smul] at h2
  rw [← h2, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

theorem inner_flow_resolventI (t : ℝ) (a b : F) :
    ⟪a, U t ((U.rotate lam).isSelfAdjoint_generator.resolventI hρ.ne' b)⟫_ℂ =
      starRingEnd ℂ (Complex.I * ⟪b, U.laplace (ρ - Complex.I * lam) (U (-t) a)⟫_ℂ) := by
  have h2 : ⟪a, U t ((U.rotate lam).isSelfAdjoint_generator.resolventI hρ.ne' b)⟫_ℂ =
      ⟪U (-t) a, (U.rotate lam).isSelfAdjoint_generator.resolventI hρ.ne' b⟫_ℂ := by
    rw [UnitaryFlow.inner_apply_left, neg_neg]
  rw [h2, ← inner_conj_symm, IsSelfAdjoint.inner_resolventI,
    resolventI_neg_eq_laplace U lam hρ, inner_smul_right]

theorem inner_flowBump (x y : F) : ⟪flowBump U lam hρ x, y⟫_ℂ = ⟪x, flowBump U lam hρ y⟫_ℂ := by
  set hA := (U.rotate lam).isSelfAdjoint_generator
  have h2 : ∀ x y, ⟪hA.resolventI (neg_ne_zero.2 hρ.ne') x, y⟫_ℂ =
      ⟪x, hA.resolventI hρ.ne' y⟫_ℂ := fun x y ↦ by
    rw [← inner_conj_symm, ← hA.inner_resolventI hρ.ne', inner_conj_symm]
  change ⟪((ρ ^ 2 : ℝ) : ℂ) • hA.resolventI hρ.ne' (hA.resolventI (neg_ne_zero.2 hρ.ne') x), y⟫_ℂ =
    ⟪x, ((ρ ^ 2 : ℝ) : ℂ) • hA.resolventI hρ.ne' (hA.resolventI (neg_ne_zero.2 hρ.ne') y)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hA.inner_resolventI, h2,
    ← mul_apply_eq_comp (hA.resolventI hρ.ne'), (hA.commute_resolventI _ _).eq,
    mul_apply_eq_comp]

/-- **The bump functions commute with every bounded operator that commutes with the group.** -/
theorem flowBump_comm {T : F →L[ℂ] F} (hT : ∀ t x, T (U t x) = U t (T x)) (x : F) :
    flowBump U lam hρ (T x) = T (flowBump U lam hρ x) := by
  have h1 : ∀ x y, (x, y) ∈ (U.rotate lam).generator.graph →
      (T x, T y) ∈ (U.rotate lam).generator.graph := fun x y hxy ↦ by
    have h2 := U.mem_graph_generator.1 (UnitaryFlow.mem_generator_graph_of_rotate lam hxy)
    have h3 := ((T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).congr_deriv
      (map_smul T _ _)
    have h4 : (T x, T (y + (lam : ℂ) • x)) ∈ U.generator.graph :=
      U.mem_graph_generator.2 (h3.congr_of_eventuallyEq (.of_forall fun t ↦ (hT t x).symm))
    have h5 := UnitaryFlow.mem_generator_graph_rotate lam h4
    rwa [map_add, map_smul, add_sub_cancel_right] at h5
  have hA := (U.rotate lam).isSelfAdjoint_generator
  have h2 : ∀ {μ : ℝ} (hμ : μ ≠ 0) x, hA.resolventI hμ (T x) = T (hA.resolventI hμ x) :=
    fun hμ x ↦ by
      have h3 := hA.resolventI_apply_add hμ (h1 _ _ (hA.resolventI_mem_graph hμ x))
      rwa [map_sub, map_smul, sub_add_cancel] at h3
  change ((ρ ^ 2 : ℝ) : ℂ) • hA.resolventI hρ.ne' (hA.resolventI (neg_ne_zero.2 hρ.ne') (T x)) =
    T (((ρ ^ 2 : ℝ) : ℂ) • hA.resolventI hρ.ne' (hA.resolventI (neg_ne_zero.2 hρ.ne') x))
  rw [h2, h2, map_smul]

omit hρ in
/-- The resolvents preserve a closed subspace that the group preserves. -/
theorem resolventI_mem_of_preserves {W : Submodule ℂ F} (hW : U.Preserves W)
    (hc : IsClosed (W : Set F)) {μ : ℝ} (hμ : 0 < μ) {w : F} (hw : w ∈ W) :
    (U.rotate lam).isSelfAdjoint_generator.resolventI hμ.ne' w ∈ W ∧
      (U.rotate lam).isSelfAdjoint_generator.resolventI (neg_ne_zero.2 hμ.ne') w ∈ W := by
  have hz : 0 < (μ - Complex.I * lam : ℂ).re := by rwa [UnitaryFlow.re_sub_I_mul]
  constructor
  · have : CompleteSpace W := hc.completeSpace_coe
    rw [← W.orthogonal_orthogonal]
    refine (Submodule.mem_orthogonal' _ _).2 fun b hb ↦ ?_
    rw [IsSelfAdjoint.inner_resolventI, resolventI_neg_eq_laplace U lam hμ, inner_smul_right]
    rw [(Submodule.mem_orthogonal _ _).1 (hW.orthogonal.laplace_mem
      W.isClosed_orthogonal hz hb) _ hw, mul_zero]
  · rw [resolventI_neg_eq_laplace U lam hμ]
    exact W.smul_mem _ (hW.laplace_mem hc hz hw)

/-- **The bump function of the generator is close to one on a band and small on the rest.** -/
theorem flowBump_bounds {W W' : Submodule ℂ F} {δ γ : ℝ} (hδ : 0 ≤ δ) (hδρ : 2 * δ ≤ ρ)
    (hργ : 2 * ρ ≤ γ) (hW : U.Preserves W) (hWc : IsClosed (W : Set F)) (hW' : U.Preserves W')
    (hWc' : IsClosed (W' : Set F)) (hWδ : ∀ w ∈ W, ∃ y ∈ W, (w, y) ∈ U.generator.graph ∧
      ‖y - (lam : ℂ) • w‖ ≤ δ * ‖w‖)
    (hWγ : ∀ x y, (x, y) ∈ U.generator.graph → x ∈ W' → γ * ‖x‖ ≤ ‖y - (lam : ℂ) • x‖) :
    (∀ w ∈ W, flowBump U lam hρ w ∈ W) ∧ (∀ w ∈ W', flowBump U lam hρ w ∈ W') ∧
      (∀ w ∈ W, ‖flowBump U lam hρ w - w‖ ≤ 1 / 4 * ‖w‖) ∧
        ∀ w ∈ W', ‖flowBump U lam hρ w‖ ≤ 1 / 4 * ‖w‖ := by
  have h1 := fun {w} (hw : w ∈ W) ↦ resolventI_mem_of_preserves U lam hW hWc hρ hw
  have h2 := fun {w} (hw : w ∈ W') ↦ resolventI_mem_of_preserves U lam hW' hWc' hρ hw
  refine ⟨fun w hw ↦ W.smul_mem _ (h1 (h1 hw).2).1, fun w hw ↦ W'.smul_mem _ (h2 (h2 hw).2).1,
    fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨y, hy, hwy, hn⟩ := hWδ w hw
    obtain ⟨y', -, hyy, hn'⟩ := hWδ (y - (lam : ℂ) • w) (W.sub_mem hy (W.smul_mem _ hw))
    exact norm_resolventBump_sub_le _ hρ.ne' hδ (by nlinarith)
      (UnitaryFlow.mem_generator_graph_rotate lam hwy)
      (UnitaryFlow.mem_generator_graph_rotate lam hyy) hn' hn
  · refine norm_resolventBump_le _ hρ.ne' (γ := γ) (by nlinarith) (fun w hw ↦ (h2 hw).2)
      (fun x y hxy hx ↦ ?_) (fun w hw ↦ (h2 hw).1) hw
    have h3 := UnitaryFlow.mem_generator_graph_of_rotate lam hxy
    have h4 := hWγ _ _ h3 hx
    rw [add_sub_cancel_right] at h4
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by have := norm_nonneg x; nlinarith) h4 2

end Bump

/-- **The bump functions preserve the weak convergence.** -/
theorem TendstoWeakly.flowBump [l.IsCountablyGenerated] (h : FlowConverges l v u N V) (lam : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {x : I → E} {x' : K} (hx : TendstoWeakly l v u N V x x') :
    TendstoWeakly l v u N V (fun i ↦ flowBump (N i) lam hρ (x i)) (flowBump V lam hρ x') := by
  have hz : 0 < (ρ - Complex.I * lam : ℂ).re := by rwa [UnitaryFlow.re_sub_I_mul]
  have h1 : TendstoWeakly l v u N V (fun i ↦ ((N i).rotate lam).isSelfAdjoint_generator.resolventI
      (neg_ne_zero.2 hρ.ne') (x i)) ((V.rotate lam).isSelfAdjoint_generator.resolventI
        (neg_ne_zero.2 hρ.ne') x') := by
    simp only [resolventI_neg_eq_laplace _ lam hρ]
    exact (hx.laplace h hz).smul _
  refine TendstoWeakly.smul (x := fun i ↦ ((N i).rotate lam).isSelfAdjoint_generator.resolventI
    hρ.ne' (((N i).rotate lam).isSelfAdjoint_generator.resolventI (neg_ne_zero.2 hρ.ne') (x i)))
    (x' := (V.rotate lam).isSelfAdjoint_generator.resolventI hρ.ne'
      ((V.rotate lam).isSelfAdjoint_generator.resolventI (neg_ne_zero.2 hρ.ne') x')) ?_ _
  refine ⟨?_, fun X t ↦ ?_⟩
  · obtain ⟨C, hC⟩ := h1.1
    refine ⟨|ρ|⁻¹ * C, hC.mono fun i hi ↦ ?_⟩
    rw [inv_mul_eq_div, le_div_iff₀ (abs_pos.2 hρ.ne'), mul_comm]
    exact (((N i).rotate lam).isSelfAdjoint_generator.mul_norm_resolventI_le hρ.ne' _).trans hi
  · dsimp only
    rw [inner_flow_resolventI V lam hρ]
    refine Tendsto.congr (fun i ↦ (inner_flow_resolventI (N i) lam hρ t _ _).symm) ?_
    exact (Complex.continuous_conj.tendsto _).comp
      ((h1.tendsto_inner_laplace h hz X (-t)).const_mul _)

/-! ### Approximation by words in the resolvents -/

/-- The error of a scalar product for approximations of the two vectors. -/
theorem norm_inner_sub_inner_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {a b a₀ b₀ : F} {G : F → F} {c A B ε : ℝ} (hc : 0 ≤ c) (hG : ∀ x y, G (x - y) = G x - G y)
    (hGc : ∀ x, ‖G x‖ ≤ c * ‖x‖) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (haε : ‖a - a₀‖ ≤ ε)
    (hbε : ‖b - b₀‖ ≤ ε) (hε : ε ≤ 1) (hA : 0 ≤ A) :
    ‖⟪a, G b⟫_ℂ - ⟪a₀, G b₀⟫_ℂ‖ ≤ ε * (c * (A + B + 1)) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans haε
  have h1 : ⟪a, G b⟫_ℂ - ⟪a₀, G b₀⟫_ℂ = ⟪a - a₀, G b⟫_ℂ + ⟪a₀, G (b - b₀)⟫_ℂ := by
    rw [hG, inner_sub_left, inner_sub_right]
    ring
  have h2 : ‖a₀‖ ≤ A + 1 := by
    have h3 := norm_sub_le a (a - a₀)
    rw [sub_sub_cancel] at h3
    linarith
  rw [h1]
  calc _ ≤ ‖a - a₀‖ * ‖G b‖ + ‖a₀‖ * ‖G (b - b₀)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ε * (c * B) + (A + 1) * (c * ε) := by
        gcongr
        · exact (hGc b).trans (by gcongr)
        · exact (hGc _).trans (by gcongr)
    _ = _ := by ring

/-- Symmetric operators that preserve the weak convergence. -/
structure IsWord (l : Filter I) (v : I → 𝒜 → E) (u : 𝒜 → K) (N : I → UnitaryFlow E)
    (V : UnitaryFlow K) (T : I → E →L[ℂ] E) (T' : K →L[ℂ] K) : Prop where
  inner : ∀ i x y, ⟪T i x, y⟫_ℂ = ⟪x, T i y⟫_ℂ
  inner' : ∀ x y, ⟪T' x, y⟫_ℂ = ⟪x, T' y⟫_ℂ
  apply : ∀ x x', TendstoWeakly l v u N V x x' → TendstoWeakly l v u N V (fun i ↦ T i (x i)) (T' x')

/-- Vectors that are approximated by words applied to the given vectors, uniformly. -/
def TendstoWords (l : Filter I) (v : I → 𝒜 → E) (u : 𝒜 → K) (N : I → UnitaryFlow E)
    (V : UnitaryFlow K) (a : I → E) (a' : K) : Prop :=
  ∀ ε > 0, ∃ T T' X, IsWord l v u N V T T' ∧ (∀ᶠ i in l, ‖a i - T i (v i X)‖ ≤ ε) ∧
    ‖a' - T' (u X)‖ ≤ ε

omit [CompleteSpace E] [CompleteSpace K] in
theorem isWord_one : IsWord l v u N V (fun _ ↦ 1) 1 := 
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ h⟩

omit [CompleteSpace E] [CompleteSpace K] in
theorem IsWord.one_sub {T : I → E →L[ℂ] E} {T' : K →L[ℂ] K} (h : IsWord l v u N V T T') :
    IsWord l v u N V (fun i ↦ 1 - T i) (1 - T') where
  inner i x y := by
    change ⟪x - T i x, y⟫_ℂ = ⟪x, y - T i y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, h.inner]
  inner' x y := by
    change ⟪x - T' x, y⟫_ℂ = ⟪x, y - T' y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, h.inner']
  apply x x' hx := hx.sub (h.apply x x' hx)

omit [CompleteSpace E] in
theorem inner_smoothStep {s : E →L[ℂ] E} (hs : ∀ x y, ⟪s x, y⟫_ℂ = ⟪x, s y⟫_ℂ) (n : ℕ) :
    ∀ x y, ⟪smoothStep s n x, y⟫_ℂ = ⟪x, smoothStep s n y⟫_ℂ := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    intro x y
    change ⟪(3 : ℂ) • smoothStep s n (smoothStep s n x) -
      (2 : ℂ) • smoothStep s n (smoothStep s n (smoothStep s n x)), y⟫_ℂ =
        ⟪x, (3 : ℂ) • smoothStep s n (smoothStep s n y) -
          (2 : ℂ) • smoothStep s n (smoothStep s n (smoothStep s n y))⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, ih, ih, ih, ih, ih, map_ofNat, map_ofNat]

omit [CompleteSpace E] in
theorem commute_smoothStep {s t : E →L[ℂ] E} (h : ∀ x, s (t x) = t (s x)) (n : ℕ) :
    ∀ x, smoothStep s n (t x) = t (smoothStep s n x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    change (3 : ℂ) • smoothStep s n (smoothStep s n (t x)) -
      (2 : ℂ) • smoothStep s n (smoothStep s n (smoothStep s n (t x))) =
        t ((3 : ℂ) • smoothStep s n (smoothStep s n x) -
          (2 : ℂ) • smoothStep s n (smoothStep s n (smoothStep s n x)))
    rw [ih, ih, ih, map_sub, map_smul, map_smul]

theorem isWord_smoothStep [l.IsCountablyGenerated] (h : FlowConverges l v u N V) (lam : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (n : ℕ) : IsWord l v u N V (fun i ↦ smoothStep (flowBump (N i) lam hρ) n)
      (smoothStep (flowBump V lam hρ) n) where
  inner i := inner_smoothStep (inner_flowBump (N i) lam hρ) n
  inner' := inner_smoothStep (inner_flowBump V lam hρ) n
  apply := by
    induction n with
    | zero => exact fun x x' hx ↦ hx.flowBump h lam hρ
    | succ n ih =>
      exact fun x x' hx ↦ ((ih _ _ (ih _ _ hx)).smul 3).sub ((ih _ _ (ih _ _ (ih _ _ hx))).smul 2)

omit [CompleteSpace E] [CompleteSpace K] in
theorem TendstoWords.exists_norm_le {a : I → E} {a' : K} (h : FlowConverges l v u N V)
    (ha : TendstoWords l v u N V a a') : ∃ C, 0 ≤ C ∧ (∀ᶠ i in l, ‖a i‖ ≤ C) ∧ ‖a'‖ ≤ C := by
  obtain ⟨T, T', X, hT, h1, h2⟩ := ha 1 one_pos
  obtain ⟨C, hC⟩ := (hT.apply _ _ (h.tendstoWeakly X)).1
  refine ⟨max (1 + C) ‖a'‖, le_max_of_le_right (norm_nonneg _), ?_, le_max_right _ _⟩
  filter_upwards [h1, hC] with i hi hi'
  refine le_max_of_le_left ?_
  have h3 := norm_add_le (a i - T i (v i X)) (T i (v i X))
  rw [sub_add_cancel] at h3
  linarith

omit [CompleteSpace E] [CompleteSpace K] in
/-- **The scalar products of approximated vectors converge**, also with operators `G_i` between them
that preserve the weak convergence. -/
theorem TendstoWords.tendsto_inner {a b : I → E} {a' b' : K} (h : FlowConverges l v u N V)
    (ha : TendstoWords l v u N V a a') (hb : TendstoWords l v u N V b b') {G : I → E → E}
    {G' : K → K} {c : ℝ} (hc : 0 ≤ c) (hG : ∀ i x y, G i (x - y) = G i x - G i y)
    (hG' : ∀ x y, G' (x - y) = G' x - G' y) (hGc : ∀ i x, ‖G i x‖ ≤ c * ‖x‖)
    (hGc' : ∀ x, ‖G' x‖ ≤ c * ‖x‖)
    (hGw : ∀ x x', TendstoWeakly l v u N V x x' →
      TendstoWeakly l v u N V (fun i ↦ G i (x i)) (G' x')) :
    Tendsto (fun i ↦ ⟪a i, G i (b i)⟫_ℂ) l (𝓝 ⟪a', G' b'⟫_ℂ) := by
  obtain ⟨A, hA0, hA, hA'⟩ := ha.exists_norm_le h
  obtain ⟨B, hB0, hB, hB'⟩ := hb.exists_norm_le h
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (c * (A + B + 1)) ≤ η / 4 := by
    refine ⟨min 1 (η / (4 * (c * (A + B + 1) + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : 0 ≤ c * (A + B + 1) := by positivity
    calc _ ≤ η / (4 * (c * (A + B + 1) + 1)) * (c * (A + B + 1)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h1
      _ ≤ η / (4 * (c * (A + B + 1) + 1)) * (c * (A + B + 1) + 1) := by gcongr; linarith
      _ = η / 4 := by field_simp
  obtain ⟨T, T', X, hT, h1, h1'⟩ := ha ε hε
  obtain ⟨R, R', Y, hR, h2, h2'⟩ := hb ε hε
  -- the scalar products of the words
  have h3 : Tendsto (fun i ↦ ⟪T i (v i X), G i (R i (v i Y))⟫_ℂ) l
      (𝓝 ⟪T' (u X), G' (R' (u Y))⟫_ℂ) := by
    have h4 := (hT.apply _ _ (hGw _ _ (hR.apply _ _ (h.tendstoWeakly Y)))).2 X 0
    simp only [UnitaryFlow.map_zero] at h4
    simp only [hT.inner, hT.inner']
    exact h4
  -- the errors
  have h5 : ∀ᶠ i in l, ‖⟪a i, G i (b i)⟫_ℂ - ⟪T i (v i X), G i (R i (v i Y))⟫_ℂ‖ ≤ η / 4 := by
    filter_upwards [hA, hB, h1, h2] with i k1 k2 k3 k4
    exact (norm_inner_sub_inner_le hc (hG i) (hGc i) k1 k2 k3 k4 hε1 hA0).trans hε2
  have h6 := (norm_inner_sub_inner_le hc hG' hGc' hA' hB' h1' h2' hε1 hA0).trans hε2
  filter_upwards [h5, Metric.tendsto_nhds.1 h3 (η / 4) (by positivity)] with i k1 k2
  rw [dist_eq_norm] at k2 ⊢
  have h7 := norm_add₃_le (a := ⟪a i, G i (b i)⟫_ℂ - ⟪T i (v i X), G i (R i (v i Y))⟫_ℂ)
    (b := ⟪T i (v i X), G i (R i (v i Y))⟫_ℂ - ⟪T' (u X), G' (R' (u Y))⟫_ℂ)
    (c := ⟪T' (u X), G' (R' (u Y))⟫_ℂ - ⟪a', G' b'⟫_ℂ)
  rw [norm_sub_rev ⟪T' (u X), G' (R' (u Y))⟫_ℂ] at h7
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h7
  linarith

/-! ### The projection in the limit -/

section Projection

variable [l.NeBot] [l.IsCountablyGenerated] (h : FlowConverges l v u N V) (hu : DenseRange u)
  {lam ρ : ℝ} (hρ : 0 < ρ) {W W' : I → Submodule ℂ E} [∀ i, (W i).HasOrthogonalProjection]
  (hW : ∀ᶠ i in l, (∀ w ∈ W i, flowBump (N i) lam hρ w ∈ W i) ∧
    (∀ w ∈ W' i, flowBump (N i) lam hρ w ∈ W' i) ∧
    (∀ w ∈ W i, ‖flowBump (N i) lam hρ w - w‖ ≤ 1 / 4 * ‖w‖) ∧
    ∀ w ∈ W' i, ‖flowBump (N i) lam hρ w‖ ≤ 1 / 4 * ‖w‖)
  (hv : ∀ X, ∀ᶠ i in l, v i X - (W i).starProjection (v i X) ∈ W' i)

include hW hv in
omit [l.NeBot] [l.IsCountablyGenerated] [CompleteSpace K] in
/-- The projections in the finite systems are close to the polynomials of the bump functions. -/
theorem norm_smoothStep_sub_projection_le (n : ℕ) (X : 𝒜) : ∀ᶠ i in l,
    ‖smoothStep (flowBump (N i) lam hρ) n (v i X) - (W i).starProjection (v i X)‖ ≤
      (7 / 8) ^ n * ‖v i X‖ := by
  filter_upwards [hW, hv X] with i ⟨k1, k2, k3, k4⟩ k5
  have h1 := norm_smoothStep_sub_le k1 k2 k3 k4 n ((W i).starProjection_apply_mem (v i X)) k5
  rw [add_sub_cancel] at h1
  refine h1.trans ?_
  have h2 := (W i).norm_starProjection_apply_le (v i X)
  have h3 := norm_sub_le (v i X) ((W i).starProjection (v i X))
  have h4 : ‖(W i).starProjection (v i X)‖ + ‖v i X - (W i).starProjection (v i X)‖ ≤
      4 * ‖v i X‖ := by linarith [norm_nonneg (v i X)]
  calc _ ≤ (7 / 8 : ℝ) ^ n * (1 / 4) * (4 * ‖v i X‖) := by gcongr
    _ = _ := by ring

include h hu hW hv in
/-- The polynomials in the limit are a Cauchy sequence. -/
theorem norm_smoothStep_sub_smoothStep_le (n m : ℕ) :
    ‖smoothStep (flowBump V lam hρ) n - smoothStep (flowBump V lam hρ) m‖ ≤
      (7 / 8) ^ n + (7 / 8) ^ m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine hu.induction_on (p := fun x ↦ ‖(smoothStep (flowBump V lam hρ) n -
    smoothStep (flowBump V lam hρ) m) x‖ ≤ ((7 / 8) ^ n + (7 / 8) ^ m) * ‖x‖) x
      (isClosed_le (by fun_prop) (by fun_prop)) fun X ↦ ?_
  have hn := isWord_smoothStep h lam hρ n
  have hm := isWord_smoothStep h lam hρ m
  -- the norms converge
  have hw := ((hn.apply _ _ (h.tendstoWeakly X)).sub (hm.apply _ _ (h.tendstoWeakly X)))
  have h1 := ((hn.apply _ _ hw).sub (hm.apply _ _ hw)).2 X 0
  simp only [UnitaryFlow.map_zero] at h1
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  have h3 : ∀ i, (⟪v i X, smoothStep (flowBump (N i) lam hρ) n
      (smoothStep (flowBump (N i) lam hρ) n (v i X) -
        smoothStep (flowBump (N i) lam hρ) m (v i X)) -
        smoothStep (flowBump (N i) lam hρ) m (smoothStep (flowBump (N i) lam hρ) n (v i X) -
          smoothStep (flowBump (N i) lam hρ) m (v i X))⟫_ℂ).re =
      ‖smoothStep (flowBump (N i) lam hρ) n (v i X) -
        smoothStep (flowBump (N i) lam hρ) m (v i X)‖ ^ 2 := fun i ↦ by
    rw [inner_sub_right, ← hn.inner, ← hm.inner, ← inner_sub_left]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h4 : (⟪u X, smoothStep (flowBump V lam hρ) n
      (smoothStep (flowBump V lam hρ) n (u X) - smoothStep (flowBump V lam hρ) m (u X)) -
        smoothStep (flowBump V lam hρ) m (smoothStep (flowBump V lam hρ) n (u X) -
          smoothStep (flowBump V lam hρ) m (u X))⟫_ℂ).re =
      ‖smoothStep (flowBump V lam hρ) n (u X) - smoothStep (flowBump V lam hρ) m (u X)‖ ^ 2 := by
    rw [inner_sub_right, ← hn.inner', ← hm.inner', ← inner_sub_left]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [Function.comp_def, h3] at h2
  rw [h4] at h2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine le_of_tendsto_of_tendsto h2 (((h.tendsto_norm X).pow 2).const_mul _) ?_
  filter_upwards [norm_smoothStep_sub_projection_le hρ hW hv n X,
    norm_smoothStep_sub_projection_le hρ hW hv m X] with i k1 k2
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have k3 := norm_sub_le_norm_sub_add_norm_sub (smoothStep (flowBump (N i) lam hρ) n (v i X))
    ((W i).starProjection (v i X)) (smoothStep (flowBump (N i) lam hρ) m (v i X))
  rw [norm_sub_rev ((W i).starProjection (v i X))] at k3
  linarith

include h hu hW hv in
/-- **The projection on the band in the limit.** It commutes with every bounded operator that
commutes with the group, such as the group itself and its symmetries. The parts in the band
of the vectors `v_i X`, and the other parts, are approximated by words applied to these vectors, so
their scalar products converge to those of `P u X`, and of `u X - P u X`
(`LGT.TendstoWords.tendsto_inner`). -/
theorem FlowConverges.exists_projection : ∃ P : K →L[ℂ] K,
    (∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) ∧ (∀ x, P (P x) = P x) ∧
    (∀ T : K →L[ℂ] K, (∀ t x, T (V t x) = V t (T x)) → ∀ x, P (T x) = T (P x)) ∧
    (∀ X, TendstoWords l v u N V (fun i ↦ (W i).starProjection (v i X)) (P (u X))) ∧
    ∀ X, TendstoWords l v u N V (fun i ↦ v i X - (W i).starProjection (v i X)) (u X - P (u X)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hq := norm_smoothStep_sub_smoothStep_le h hu hρ hW hv
  obtain ⟨P, hP⟩ : ∃ P, Tendsto (smoothStep (flowBump V lam hρ)) atTop (𝓝 P) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := (h0.eventually_lt_const (by positivity : 0 < ε / 2)).exists
    refine ⟨n, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : (7 / 8 : ℝ) ^ m ≤ (7 / 8) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith [hq m n]
  have hPx : ∀ x, Tendsto (fun n ↦ smoothStep (flowBump V lam hρ) n x) atTop (𝓝 (P x)) :=
    fun x ↦ ((ContinuousLinearMap.apply ℂ K x).continuous.tendsto P).comp hP
  have hPn : ∀ n x, ‖smoothStep (flowBump V lam hρ) n x - P x‖ ≤ (7 / 8) ^ n * ‖x‖ := fun n x ↦ by
    have h1 : Tendsto (fun m ↦ ((7 / 8 : ℝ) ^ n + (7 / 8) ^ m) * ‖x‖) atTop
        (𝓝 ((7 / 8 : ℝ) ^ n * ‖x‖)) := by
      simpa using (h0.const_add ((7 / 8 : ℝ) ^ n)).mul_const ‖x‖
    refine le_of_tendsto_of_tendsto' ((hPx x).const_sub _).norm h1 fun m ↦ ?_
    exact ((smoothStep (flowBump V lam hρ) n - smoothStep (flowBump V lam hρ) m).le_opNorm
      x).trans (mul_le_mul_of_nonneg_right (hq n m) (norm_nonneg _))
  have hsym : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := fun x y ↦
    tendsto_nhds_unique ((hPx x).inner tendsto_const_nhds)
      ((tendsto_const_nhds.inner (hPx y)).congr fun n ↦
        ((isWord_smoothStep h lam hρ n).inner' x y).symm)
  -- a power that is small for a given vector
  have hsmall : ∀ X, ∀ ε > 0, ∃ n : ℕ, (7 / 8 : ℝ) ^ n * (‖u X‖ + 1) ≤ ε := fun X ε hε ↦ by
    have h1 := h0.mul_const (‖u X‖ + 1)
    rw [zero_mul] at h1
    exact (h1.eventually_le_const hε).exists
  have hlocal : ∀ X, ∀ᶠ i in l, ‖v i X‖ ≤ ‖u X‖ + 1 := fun X ↦
    (h.tendsto_norm X).eventually_le_const (lt_add_one _)
  have hpart : ∀ X, TendstoWords l v u N V (fun i ↦ (W i).starProjection (v i X)) (P (u X)) :=
    fun X ε hε ↦ by
      obtain ⟨n, hn⟩ := hsmall X ε hε
      refine ⟨_, _, X, isWord_smoothStep h lam hρ n, ?_, ?_⟩
      · filter_upwards [norm_smoothStep_sub_projection_le hρ hW hv n X, hlocal X] with i k1 k2
        rw [norm_sub_rev]
        exact (k1.trans (mul_le_mul_of_nonneg_left k2 (by positivity))).trans hn
      · rw [norm_sub_rev]
        refine (hPn n _).trans (le_trans ?_ hn)
        gcongr
        linarith
  have hrest : ∀ X, TendstoWords l v u N V (fun i ↦ v i X - (W i).starProjection (v i X))
      (u X - P (u X)) := fun X ε hε ↦ by
    obtain ⟨n, hn⟩ := hsmall X ε hε
    refine ⟨_, _, X, (isWord_smoothStep h lam hρ n).one_sub, ?_, ?_⟩
    · filter_upwards [norm_smoothStep_sub_projection_le hρ hW hv n X, hlocal X] with i k1 k2
      change ‖v i X - (W i).starProjection (v i X) -
        (v i X - smoothStep (flowBump (N i) lam hρ) n (v i X))‖ ≤ ε
      rw [sub_sub_sub_cancel_left]
      exact (k1.trans (mul_le_mul_of_nonneg_left k2 (by positivity))).trans hn
    · change ‖u X - P (u X) - (u X - smoothStep (flowBump V lam hρ) n (u X))‖ ≤ ε
      rw [sub_sub_sub_cancel_left]
      refine (hPn n _).trans (le_trans ?_ hn)
      gcongr
      linarith
  refine ⟨P, hsym, ?_, fun T hT x ↦ ?_, hpart, hrest⟩
  · -- the projection is orthogonal to the other part
    have h1 : ∀ X Y, ⟪P (u X), u Y - P (u Y)⟫_ℂ = 0 := fun X Y ↦ by
      have h2 := (hpart X).tendsto_inner h (hrest Y) (G := fun _ x ↦ x) (G' := fun x ↦ x)
        zero_le_one (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by rw [one_mul])
          (fun _ ↦ by rw [one_mul]) fun _ _ hx ↦ hx
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun i ↦ ?_)
      exact ((Submodule.mem_orthogonal _ _).1 ((W i).sub_starProjection_mem_orthogonal (v i Y)) _
        ((W i).starProjection_apply_mem (v i X))).symm
    have h2 : ∀ x y, ⟪x, P (y - P y)⟫_ℂ = 0 := fun x y ↦ by
      refine hu.induction_on₂ (p := fun x y ↦ ⟪x, P (y - P y)⟫_ℂ = 0)
        (isClosed_eq (by fun_prop) continuous_const) (fun X Y ↦ ?_) x y
      rw [← hsym]
      exact h1 X Y
    intro x
    have h3 := h2 (P (x - P x)) x
    rw [inner_self_eq_zero, map_sub, sub_eq_zero] at h3
    exact h3.symm
  · refine tendsto_nhds_unique (hPx (T x)) ?_
    exact ((T.continuous.tendsto _).comp (hPx x)).congr fun n ↦
      (commute_smoothStep (t := T) (flowBump_comm V lam hρ hT) n x).symm

end Projection

/-- **A distance to the spectrum in the limit.** Let `a_X` be a family of vectors approximated by
words, in preserved closed subspaces `G_i` on which `‖(A_i - μ) w‖ ≥ s ‖w‖`, and let their limits
span a closed preserved subspace `M`. Then `‖(A - μ) w‖ ≥ s ‖w‖` on `M`. -/
theorem FlowConverges.mul_norm_le [l.NeBot] [l.IsCountablyGenerated]
    (h : FlowConverges l v u N V) {ι : Type*} {a : ι → I → E} {a' : ι → K}
    (ha : ∀ j, TendstoWords l v u N V (a j) (a' j)) {G : I → Submodule ℂ E} {μ s : ℝ} (hs : 0 ≤ s)
    (hG : ∀ᶠ i in l, (N i).Preserves (G i) ∧ IsClosed (G i : Set E) ∧
      ∀ p w, (p, w) ∈ (N i).generator.graph → p ∈ G i → s * ‖p‖ ≤ ‖w - (μ : ℂ) • p‖)
    (haG : ∀ j, ∀ᶠ i in l, a j i ∈ G i) {M : Submodule ℂ K}
    (hM : (M : Set K) ⊆ closure (range a')) {x y : K} (hxy : (x, y) ∈ V.generator.graph)
    (hx : x ∈ M) (hy : y ∈ M) : s * ‖x‖ ≤ ‖y - (μ : ℂ) • x‖ := by
  have hz : 0 < ((1 : ℝ) - Complex.I * μ : ℂ).re := by
    rw [UnitaryFlow.re_sub_I_mul]
    exact one_pos
  have hone : ((1 : ℝ) - Complex.I * μ : ℂ).re = 1 := UnitaryFlow.re_sub_I_mul _ _
  have h1 : ∀ y ∈ M, (s ^ 2 + 1 ^ 2) * ‖V.laplace ((1 : ℝ) - Complex.I * μ) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hc : IsClosed {y : K | (s ^ 2 + 1 ^ 2) *
        ‖V.laplace ((1 : ℝ) - Complex.I * μ) y‖ ^ 2 ≤ ‖y‖ ^ 2} :=
      isClosed_le (continuous_const.mul ((UnitaryFlow.continuous_laplace hz).norm.pow 2))
        (continuous_norm.pow 2)
    refine fun y hy ↦ closure_minimal ?_ hc (hM hy)
    rintro _ ⟨j, rfl⟩
    have h2 := (Complex.continuous_re.tendsto _).comp ((ha j).tendsto_inner h (ha j)
      (G := fun i ↦ (N i).laplace ((1 : ℝ) - Complex.I * μ))
      (G' := V.laplace ((1 : ℝ) - Complex.I * μ)) zero_le_one
      (fun _ _ _ ↦ UnitaryFlow.laplace_sub hz _ _) (fun _ _ ↦ UnitaryFlow.laplace_sub hz _ _)
      (fun i x ↦ by
        have := UnitaryFlow.norm_laplace_le (V := N i) hz x
        rwa [hone, one_mul, ← one_mul ‖x‖] at this)
      (fun x ↦ by
        have := UnitaryFlow.norm_laplace_le (V := V) hz x
        rwa [hone, one_mul, ← one_mul ‖x‖] at this)
      fun _ _ hx ↦ hx.laplace h hz)
    have h3 := (Complex.continuous_re.tendsto _).comp ((ha j).tendsto_inner h (ha j)
      (G := fun _ x ↦ x) (G' := fun x ↦ x) zero_le_one (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ by rw [one_mul]) (fun _ ↦ by rw [one_mul]) fun _ _ hx ↦ hx)
    have h4 := UnitaryFlow.re_mul_norm_laplace_sq (V := V) hz (a' j)
    rw [hone, one_mul] at h4
    have h5 : ‖a' j‖ ^ 2 = (⟪a' j, a' j⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    change (s ^ 2 + 1 ^ 2) * ‖V.laplace ((1 : ℝ) - Complex.I * μ) (a' j)‖ ^ 2 ≤ ‖a' j‖ ^ 2
    rw [h4, h5]
    refine le_of_tendsto_of_tendsto (h2.const_mul _) h3 ?_
    filter_upwards [hG, haG j] with i hi hi'
    have h6 := UnitaryFlow.re_mul_norm_laplace_sq (V := N i) hz (a j i)
    rw [hone, one_mul] at h6
    change (s ^ 2 + 1 ^ 2) * (⟪a j i, (N i).laplace ((1 : ℝ) - Complex.I * μ) (a j i)⟫_ℂ).re ≤
      (⟪a j i, a j i⟫_ℂ).re
    rw [← h6, show (⟪a j i, a j i⟫_ℂ).re = ‖a j i‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    exact hi.1.mul_norm_laplace_sq_le hi.2.1 hs one_pos hi.2.2 hi'
  have h3 := UnitaryFlow.laplace_apply_of_mem_graph hz hxy
  have h4 := h1 (((1 : ℝ) - Complex.I * μ : ℂ) • x + Complex.I • y)
    (M.add_mem (M.smul_mem _ hx) (M.smul_mem _ hy))
  rw [h3, UnitaryFlow.norm_smul_add_I_smul_sq hxy] at h4
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [mul_pow]
  linarith

end LGT

end

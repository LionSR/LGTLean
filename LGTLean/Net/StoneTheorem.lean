/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EssentialSelfAdjoint
import LGTLean.Net.Leakage.StrongLimit
import LGTLean.Net.ProductFormula.GeneratorGraph

/-!
# Self-adjoint operators and unitary groups

The strongly continuous unitary groups `V t = e^{-itA}` on a complex Hilbert space
(`ManyBody.UnitaryFlow`) and the self-adjoint operators `A`, bounded or not, are the same thing
(`ManyBody.UnitaryFlow.equivSelfAdjoint`, Stone's theorem):

* the *generator* `A` of a group (`ManyBody.UnitaryFlow.generator`), with `A x = i d/dt V(t) x` at
  `t = 0` on the domain of the `x` for which this derivative exists, is self-adjoint
  (`ManyBody.UnitaryFlow.isSelfAdjoint_generator`);
* every self-adjoint `A` is the generator of a group (`ManyBody.UnitaryFlow.ofSelfAdjoint`);
* the group is determined by its generator (`ManyBody.UnitaryFlow.eq_of_generatorGraph_le`).

For an operator `T` on a vector space `M` mapped by `J` onto a dense subspace, whose closure is
self-adjoint, there is exactly one unitary group that solves the Schrödinger equation
`d/dt V(t) J x = -i J T x` at `t = 0` for all `x` in `M`
(`ManyBody.existsUnique_unitaryFlow_operatorOn`).

A bounded operator commutes with the group if it commutes with the generator
(`ManyBody.UnitaryFlow.apply_comm_of_mapsTo`), and it is enough to check this on `M`
(`ManyBody.apply_comm_of_operatorOn`).

*Proof of existence.* For real `μ ≠ 0` let `R_μ = (A + i μ)⁻¹`, a bounded operator with
`|μ| ‖R_μ‖ ≤ 1`. The operators `A_n = (n² / 2) (R_n + R_{-n})`, that is `n² A (A² + n²)⁻¹`, are
bounded, self-adjoint and commute, and `A_n x → A x` for `x` in the domain of `A`. Hence
`‖e^{-itA_n} x - e^{-itA_m} x‖ ≤ |t| ‖A_n x - A_m x‖`, and the groups of the `A_n` converge
strongly. The generator of the limit extends `A`, and a self-adjoint operator has no proper
self-adjoint extension.

*Proof of self-adjointness.* The generator is closed and symmetric. If `ψ` is orthogonal to the
range of `A + i μ`, then `⟨V(t) x, ψ⟩ = e^{-μ t} ⟨x, ψ⟩` for `x` in the domain. The left side is
bounded in `t`, so `ψ` is orthogonal to the domain, which is dense.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The generator -/

namespace UnitaryFlow

/-- The product rule for two vectors of the domain. -/
theorem inner_generatorGraph {V : UnitaryFlow E} {x v a b : E} (hx : (x, v) ∈ V.generatorGraph)
    (ha : (a, b) ∈ V.generatorGraph) : ⟪x, b⟫_ℂ + ⟪v, a⟫_ℂ = 0 := by
  have h1 := (V.mem_generatorGraph.mp hx).inner ℂ (V.mem_generatorGraph.mp ha)
  simp only [LinearIsometry.inner_map_map, V.map_zero] at h1
  exact h1.unique (hasDerivAt_const 0 _)

variable (V : UnitaryFlow E)

/-- **The generator** `A` of the unitary group `V t = e^{-itA}`: `A x = i d/dt V(t) x` at `t = 0`,
on the domain of all `x` for which the derivative exists. -/
def generator : E →ₗ.[ℂ] E :=
  (V.generatorGraph.comap ((LinearMap.fst ℂ E E).prod
    (-Complex.I • LinearMap.snd ℂ E E))).toLinearPMap

theorem mem_graph_generator {x y : E} :
    (x, y) ∈ V.generator.graph ↔ (x, -Complex.I • y) ∈ V.generatorGraph := by
  rw [generator, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨a, b⟩ hab (h0 : a = 0)
    subst h0
    exact (smul_eq_zero.mp (V.snd_eq_of_mem hab V.generatorGraph.zero_mem)).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero)

theorem mem_generatorGraph_iff_generator {x v : E} :
    (x, v) ∈ V.generatorGraph ↔ (x, Complex.I • v) ∈ V.generator.graph := by
  rw [mem_graph_generator, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem inner_generator {x y a b : E} (hx : (x, y) ∈ V.generator.graph)
    (ha : (a, b) ∈ V.generator.graph) : ⟪y, a⟫_ℂ = ⟪x, b⟫_ℂ := by
  have h1 := inner_generatorGraph (V.mem_graph_generator.mp hx) (V.mem_graph_generator.mp ha)
  rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg] at h1
  refine mul_left_cancel₀ Complex.I_ne_zero ?_
  linear_combination h1

variable [CompleteSpace E]

/-- The averages of the orbit of `x` over short times are in the domain and tend to `x`. -/
theorem dense_domain_generator : Dense (V.generator.domain : Set E) := fun x ↦ by
  have h1 : Tendsto (fun ε : ℝ ↦ ε⁻¹ • ∫ s in (0 : ℝ)..ε, V s x) (𝓝[>] 0) (𝓝 x) := by
    have h2 := ((V.continuous x).integral_hasStrictDerivAt 0 0).hasDerivAt.tendsto_slope_zero_right
    simpa using h2
  refine mem_closure_of_tendsto h1 (.of_forall fun ε ↦ ?_)
  have h2 := V.generatorGraph.smul_mem ((ε⁻¹ : ℝ) : ℂ) (integral_mem_generatorGraph (V := V) x ε)
  rw [Prod.smul_mk, Complex.coe_smul, mem_generatorGraph_iff_generator] at h2
  exact LinearPMap.mem_domain_of_mem_graph h2

theorem isClosed_generator : V.generator.IsClosed := by
  have h1 : (V.generator.graph : Set (E × E)) =
      (fun p : E × E ↦ (p.1, -Complex.I • p.2)) ⁻¹' V.generatorGraph :=
    Set.ext fun _ ↦ V.mem_graph_generator
  rw [LinearPMap.IsClosed, h1]
  exact V.isClosed_generatorGraph.preimage (by fun_prop)

/-- Only `0` is orthogonal to the range of `A + i μ`. -/
private theorem eq_zero_of_inner_generator {μ : ℝ} (hμ : μ ≠ 0) {ψ : E}
    (hψ : ∀ x y, (x, y) ∈ V.generator.graph → ⟪y + (μ * Complex.I) • x, ψ⟫_ℂ = 0) : ψ = 0 := by
  refine V.dense_domain_generator.eq_zero_of_inner_right ℂ fun x hx ↦ ?_
  obtain ⟨y, hxy⟩ := LinearPMap.mem_domain_iff.mp hx
  have hv := V.mem_graph_generator.mp hxy
  -- `e^{μ t} ⟨V t x, ψ⟩` is constant
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (Real.exp (μ * t) : ℂ) * ⟪V t x, ψ⟫_ℂ) 0 t :=
    fun t ↦ by
      have h1 := (hasDerivAt_of_mem hv t).inner ℂ (hasDerivAt_const t ψ)
      have h2 := ((((hasDerivAt_id t).const_mul μ).exp).ofReal_comp).mul h1
      have h3 := hψ _ _ (V.mem_graph_generator.mpr (by
        have h := apply_mem_generatorGraph hv t
        rwa [map_smul] at h))
      simp only [inner_add_left, inner_smul_left, map_mul, Complex.conj_ofReal,
        Complex.conj_I] at h3
      refine h2.congr_deriv ?_
      simp only [map_smul, inner_smul_left, inner_zero_right, zero_add, map_neg, Complex.conj_I,
        neg_neg, id, mul_one, Complex.ofReal_mul]
      linear_combination (Real.exp (μ * t) : ℂ) * Complex.I * h3 +
        (Real.exp (μ * t) : ℂ) * μ * ⟪V t x, ψ⟫_ℂ * Complex.I_mul_I
  have hc : ∀ t : ℝ, ‖⟪x, ψ⟫_ℂ‖ ≤ Real.exp (μ * t) * (‖x‖ * ‖ψ‖) := fun t ↦ by
    have h1 := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul, V.map_zero] at h1
    rw [← h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    gcongr
    exact (norm_inner_le_norm _ _).trans_eq (by rw [(V t).norm_map])
  have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-s) * (‖x‖ * ‖ψ‖)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (‖x‖ * ‖ψ‖)
  refine norm_le_zero_iff.mp (ge_of_tendsto h1 (.of_forall fun s ↦ ?_))
  have h2 := hc (-s / μ)
  rwa [mul_div_cancel₀ _ hμ] at h2

/-- **The generator of a strongly continuous unitary group is self-adjoint.** -/
theorem isSelfAdjoint_generator : IsSelfAdjoint V.generator := by
  have key : ∀ μ : ℝ, μ ≠ 0 → ∀ w, ∃ x y, (x, y) ∈ V.generator.graph ∧
      y + (μ * Complex.I) • x = w := fun μ hμ ↦
    exists_add_smul_I_eq_of_isClosed V.isClosed_generator
      (fun _ _ hxy ↦ V.inner_generator hxy hxy) hμ fun _ ↦ V.eq_zero_of_inner_generator hμ
  refine isSelfAdjoint_of_surjective (μ := 1) V.dense_domain_generator
    (fun _ _ _ _ h1 h2 ↦ V.inner_generator h2 h1) (key 1 one_ne_zero) fun w ↦ ?_
  obtain ⟨x, y, hxy, hw⟩ := key (-1) (neg_ne_zero.mpr one_ne_zero) w
  exact ⟨x, y, hxy, by rw [← hw, Complex.ofReal_neg, neg_mul, neg_smul, sub_eq_add_neg]⟩

/-! ### Uniqueness and commuting operators -/

variable {V}

/-- **A bounded operator that commutes with the generator commutes with the group.** -/
theorem apply_comm_of_mapsTo {B : E →L[ℂ] E}
    (hB : ∀ x v, (x, v) ∈ V.generatorGraph → (B x, B v) ∈ V.generatorGraph) (t : ℝ) (x : E) :
    B (V t x) = V t (B x) := by
  have h1 : ∀ x ∈ V.generator.domain, B (V t x) = V t (B x) := fun x hx ↦ by
    obtain ⟨y, hxy⟩ := LinearPMap.mem_domain_iff.mp hx
    have hv := V.mem_graph_generator.mp hxy
    have hd : ∀ s : ℝ, HasDerivAt (fun s ↦ V (-1 * s) (B (V s x))) 0 s := fun s ↦ by
      have h2 := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_of_mem hv s)
      refine (hasDerivAt_apply_comp h2 (hB _ _ (apply_mem_generatorGraph hv s)) (-1)).congr_deriv ?_
      rw [neg_one_smul]
      exact (congrArg _ (neg_add_cancel _)).trans (map_zero _)
    have h2 := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    simp only [neg_one_mul, neg_zero, V.map_zero] at h2
    rw [← h2, V.apply_neg_apply]
  exact congrFun (Continuous.ext_on V.dense_domain_generator (by fun_prop) (by fun_prop) h1) x

/-- **The generator determines the group.** -/
theorem eq_of_generatorGraph_le {U : UnitaryFlow E} (h : V.generatorGraph ≤ U.generatorGraph) :
    V = U := by
  refine UnitaryFlow.ext fun t x ↦ ?_
  have h1 : ∀ x ∈ V.generator.domain, V t x = U t x := fun x hx ↦ by
    obtain ⟨y, hxy⟩ := LinearPMap.mem_domain_iff.mp hx
    have hv := V.mem_graph_generator.mp hxy
    have hd : ∀ s : ℝ, HasDerivAt (fun s ↦ U (-1 * s) (V s x)) 0 s := fun s ↦ by
      refine (hasDerivAt_apply_comp (hasDerivAt_of_mem hv s)
        (h (apply_mem_generatorGraph hv s)) (-1)).congr_deriv ?_
      rw [neg_one_smul, neg_add_cancel, map_zero]
    have h2 := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    simp only [neg_one_mul, neg_zero, V.map_zero, U.map_zero] at h2
    conv_rhs => rw [← h2, U.apply_neg_apply]
  exact congrFun (Continuous.ext_on V.dense_domain_generator (by fun_prop) (by fun_prop) h1) x

theorem generator_injective : Function.Injective (generator (E := E)) := fun V U h ↦
  eq_of_generatorGraph_le fun _ hz ↦ U.mem_generatorGraph_iff_generator.mpr
    (h ▸ V.mem_generatorGraph_iff_generator.mp hz)

/-! ### Limits of groups -/

omit [CompleteSpace E] in
/-- The orbit of a vector of the domain is Lipschitz. -/
theorem norm_apply_sub_apply_le {x v : E} (h : (x, v) ∈ V.generatorGraph) (s t : ℝ) :
    ‖V t x - V s x‖ ≤ ‖v‖ * |t - s| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun s _ ↦ (hasDerivAt_of_mem h s).hasDerivWithinAt) (fun s _ ↦ ((V s).norm_map v).le)
    convex_univ trivial trivial

theorem mem_generatorGraph_ofBounded (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (x : E) :
    (x, -Complex.I • A x) ∈ (ofBounded A hA).generatorGraph :=
  hasDerivAt_ofBounded A hA x

omit [CompleteSpace E] in
/-- Two groups with commuting bounded generators differ by at most the difference of the generators:
`‖e^{-itB} x - e^{-itA} x‖ ≤ |t| ‖B x - A x‖`. -/
theorem norm_ofBounded_sub_le [CompleteSpace E] {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (h : Commute A B) (t : ℝ) (x : E) :
    ‖ofBounded B hB t x - ofBounded A hA t x‖ ≤ |t| * ‖B x - A x‖ := by
  set U := ofBounded A hA
  set W := ofBounded B hB
  have hU : ∀ x, (x, -Complex.I • A x) ∈ U.generatorGraph := mem_generatorGraph_ofBounded A hA
  have hW : ∀ x, (x, -Complex.I • B x) ∈ W.generatorGraph := mem_generatorGraph_ofBounded B hB
  have hcomm : ∀ s x, (B - A) (W s x) = W s ((B - A) x) := fun s ↦
    DFunLike.congr_fun (((Commute.refl B).sub_left h).smul_right (-Complex.I * s)).exp_right.eq
  have hd : ∀ s : ℝ, HasDerivAt (fun s ↦ U (-1 * s) (W s x))
      (U (-1 * s) (-Complex.I • W s ((B - A) x))) s := fun s ↦ by
    refine (hasDerivAt_apply_comp (hasDerivAt_of_apply_mem (hW _)) (hU _) (-1)).congr_deriv ?_
    congr 1
    rw [← hcomm, sub_apply]
    module
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (x := 0) (y := t)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (C := ‖(B - A) x‖) (fun s _ ↦ by
      rw [(U _).norm_map, norm_smul, norm_neg, Complex.norm_I, one_mul, (W s).norm_map])
    convex_univ trivial trivial
  simp only [neg_one_mul, neg_zero, W.map_zero, U.map_zero, sub_zero, Real.norm_eq_abs] at h1
  have h2 : W t x - U t x = U t (U (-t) (W t x) - x) := by rw [map_sub, U.apply_neg_apply]
  rw [h2, (U t).norm_map, mul_comm]
  exact h1

omit [CompleteSpace E] in
/-- **A strong limit of unitary groups is a unitary group** if the orbits of a dense set of vectors
are Lipschitz uniformly along the sequence. -/
theorem exists_of_tendsto {ν : Type*} {l : Filter ν} [l.NeBot] {U : ν → UnitaryFlow E}
    (h : ∀ t x, ∃ y, Tendsto (fun n ↦ U n t x) l (𝓝 y)) {S : Set E} (hS : Dense S)
    (hlip : ∀ x ∈ S, ∃ C : ℝ, ∀ᶠ n in l, ∀ s t, ‖U n t x - U n s x‖ ≤ C * |t - s|) :
    ∃ V : UnitaryFlow E, ∀ t x, Tendsto (fun n ↦ U n t x) l (𝓝 (V t x)) := by
  choose L hL using h
  let V : ℝ → E →ₗᵢ[ℂ] E := fun t ↦
    { toLinearMap := linearMapOfTendsto (L t) (fun n ↦ (U n t).toLinearMap)
        (tendsto_pi_nhds.mpr (hL t))
      norm_map' := fun x ↦ tendsto_nhds_unique (hL t x).norm
        (by simpa only [LinearIsometry.norm_map] using tendsto_const_nhds) }
  have hV : ∀ t x, Tendsto (fun n ↦ U n t x) l (𝓝 (V t x)) := hL
  refine ⟨⟨V, fun x ↦ tendsto_nhds_unique (hV 0 x) (by simp), fun s t x ↦ ?_, fun x ↦ ?_⟩, hV⟩
  · refine tendsto_nhds_unique (hV (s + t) x) ?_
    simp only [UnitaryFlow.map_add]
    exact tendsto_isometry_apply (hV s) (hV t x)
  · refine continuous_of_mem_closure (S := S) (fun x hx ↦ ?_) (hS x)
    obtain ⟨C, hC⟩ := hlip x hx
    have h1 : ∀ s t, dist (V t x) (V s x) ≤ C * dist t s := fun s t ↦ by
      rw [dist_eq_norm, Real.dist_eq]
      exact le_of_tendsto ((hV t x).sub (hV s x)).norm (hC.mono fun n hn ↦ hn s t)
    exact (LipschitzWith.of_dist_le' fun t s ↦ h1 s t).continuous

/-- **The generator of a strong limit** contains the limits of the graphs of the generators. -/
theorem mem_generatorGraph_of_tendsto {ν : Type*} {l : Filter ν} [l.NeBot] [l.IsCountablyGenerated]
    {U : ν → UnitaryFlow E} (h : ∀ t x, Tendsto (fun n ↦ U n t x) l (𝓝 (V t x))) {x v : E}
    {z : ν → E × E} (hz : ∀ᶠ n in l, z n ∈ (U n).generatorGraph) (hlim : Tendsto z l (𝓝 (x, v))) :
    (x, v) ∈ V.generatorGraph := by
  rw [mem_generatorGraph_iff_integral]
  intro t
  have h1 := (continuous_fst.tendsto _).comp hlim
  have h2 := (continuous_snd.tendsto _).comp hlim
  have h3 := (tendsto_isometry_apply (h t) h1).sub h1
  refine tendsto_nhds_unique (h3.congr' (hz.mono fun n hn ↦
    mem_generatorGraph_iff_integral.mp hn t)) ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ ‖v‖ + 1) (.of_forall fun n ↦ ((U n).continuous _).aestronglyMeasurable) ?_
    intervalIntegrable_const (.of_forall fun s _ ↦ tendsto_isometry_apply (h s) h2)
  filter_upwards [h2.norm.eventually_le_const (lt_add_one ‖v‖)] with n hn
  exact .of_forall fun s _ ↦ by rwa [(U n s).norm_map]

end UnitaryFlow

/-! ### The resolvents of a self-adjoint operator at `i μ` -/

section Resolvent

variable [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
include hA

private theorem mul_norm_le {μ : ℝ} {x y : E} (h : (x, y) ∈ A.graph) :
    |μ| * ‖x‖ ≤ ‖y + (μ * Complex.I) • x‖ := by
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_add_smul_I_sq (hA.mem_graph_iff_inner.mp h _ _ h), mul_pow, sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- `A + i μ` is injective. -/
theorem _root_.IsSelfAdjoint.fst_eq_of_add_smul_I_eq {μ : ℝ} (hμ : μ ≠ 0) {x y x' y' : E}
    (h : (x, y) ∈ A.graph) (h' : (x', y') ∈ A.graph)
    (he : y + (μ * Complex.I) • x = y' + (μ * Complex.I) • x') : x = x' := by
  have h1 := mul_norm_le hA (μ := μ) (A.graph.sub_mem h h')
  rw [show (y - y') + (μ * Complex.I) • (x - x') = 0 by rw [← sub_eq_zero.mpr he]; module,
    norm_zero] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    ((mul_nonpos_iff_pos_imp_nonpos.mp h1).1 (abs_pos.mpr hμ)))

/-- **The resolvent `(A + i μ)⁻¹`** of a self-adjoint operator: a bounded operator with values in
the domain and `|μ| ‖(A + i μ)⁻¹ w‖ ≤ ‖w‖`. -/
theorem _root_.IsSelfAdjoint.exists_resolventI {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ R : E →L[ℂ] E, (∀ w, (R w, w - (μ * Complex.I) • R w) ∈ A.graph) ∧
      ∀ w, |μ| * ‖R w‖ ≤ ‖w‖ := by
  choose f g hfg hw using exists_add_smul_I_eq hA hμ
  have hg : ∀ w, g w = w - (μ * Complex.I) • f w := fun w ↦ eq_sub_of_add_eq (hw w)
  have hn : ∀ w, |μ| * ‖f w‖ ≤ ‖w‖ := fun w ↦ (mul_norm_le hA (hfg w)).trans_eq (by rw [hw])
  let R : E →ₗ[ℂ] E :=
    { toFun := f
      map_add' := fun a b ↦ hA.fst_eq_of_add_smul_I_eq hμ (hfg _)
        (A.graph.add_mem (hfg a) (hfg b)) (by
          rw [hw, smul_add, add_add_add_comm]
          exact congrArg₂ (· + ·) (hw a).symm (hw b).symm)
      map_smul' := fun c a ↦ hA.fst_eq_of_add_smul_I_eq hμ (hfg _)
        (A.graph.smul_mem c (hfg a)) (by
          rw [hw, RingHom.id_apply, smul_comm, ← smul_add]
          exact congrArg (c • ·) (hw a).symm) }
  refine ⟨R.mkContinuous |μ|⁻¹ fun w ↦ ?_, fun w ↦ hg w ▸ hfg w, hn⟩
  rw [← div_eq_inv_mul, le_div_iff₀ (abs_pos.mpr hμ), mul_comm]
  exact hn w

/-- **The resolvent `(A + i μ)⁻¹`** of a self-adjoint operator, for real `μ ≠ 0`. -/
def _root_.IsSelfAdjoint.resolventI {μ : ℝ} (hμ : μ ≠ 0) : E →L[ℂ] E :=
  (hA.exists_resolventI hμ).choose

variable {μ ν : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0)

theorem _root_.IsSelfAdjoint.resolventI_mem_graph (w : E) :
    (hA.resolventI hμ w, w - (μ * Complex.I) • hA.resolventI hμ w) ∈ A.graph :=
  (hA.exists_resolventI hμ).choose_spec.1 w

theorem _root_.IsSelfAdjoint.mul_norm_resolventI_le (w : E) :
    |μ| * ‖hA.resolventI hμ w‖ ≤ ‖w‖ :=
  (hA.exists_resolventI hμ).choose_spec.2 w

/-- `(A + i μ)⁻¹ (A + i μ) x = x` for `x` in the domain. -/
theorem _root_.IsSelfAdjoint.resolventI_apply_add {x y : E} (h : (x, y) ∈ A.graph) :
    hA.resolventI hμ (y + (μ * Complex.I) • x) = x :=
  hA.fst_eq_of_add_smul_I_eq hμ (hA.resolventI_mem_graph hμ _) h (sub_add_cancel _ _)

theorem _root_.IsSelfAdjoint.resolventI_apply_snd {x y : E} (h : (x, y) ∈ A.graph) :
    hA.resolventI hμ y = x - (μ * Complex.I) • hA.resolventI hμ x := by
  rw [eq_sub_iff_add_eq, ← map_smul, ← map_add, hA.resolventI_apply_add hμ h]

/-- The resolvent commutes with the operator. -/
theorem _root_.IsSelfAdjoint.resolventI_mapsTo {x y : E} (h : (x, y) ∈ A.graph) :
    (hA.resolventI hμ x, hA.resolventI hμ y) ∈ A.graph := by
  rw [hA.resolventI_apply_snd hμ h]
  exact hA.resolventI_mem_graph hμ x

/-- The resolvents commute. -/
theorem _root_.IsSelfAdjoint.commute_resolventI :
    Commute (hA.resolventI hμ) (hA.resolventI hν) :=
  ContinuousLinearMap.ext fun w ↦ by
    have h1 := hA.resolventI_mapsTo hν (hA.resolventI_mem_graph hμ w)
    have h2 := hA.resolventI_apply_add hμ h1
    rwa [map_sub, map_smul, sub_add_cancel] at h2

/-- The adjoint of `(A + i μ)⁻¹` is `(A - i μ)⁻¹`. -/
theorem _root_.IsSelfAdjoint.inner_resolventI (w z : E) :
    ⟪hA.resolventI hμ w, z⟫_ℂ = ⟪w, hA.resolventI (neg_ne_zero.mpr hμ) z⟫_ℂ := by
  have h1 := hA.mem_graph_iff_inner.mp (hA.resolventI_mem_graph (neg_ne_zero.mpr hμ) z) _ _
    (hA.resolventI_mem_graph hμ w)
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg] at h1
  linear_combination -h1

/-- `i μ (A + i μ)⁻¹ → 1` strongly as `|μ| → ∞`. -/
theorem _root_.IsSelfAdjoint.tendsto_smul_resolventI {ι : Type*} {l : Filter ι} {m : ι → ℝ}
    (hm : ∀ i, m i ≠ 0) (hlim : Tendsto (fun i ↦ |m i|) l atTop) (w : E) :
    Tendsto (fun i ↦ (m i * Complex.I) • hA.resolventI (hm i) w) l (𝓝 w) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx, hwx⟩ := Metric.mem_closure_iff.mp (hA.dense_domain w) (ε / 3) (by positivity)
  obtain ⟨y, hxy⟩ := LinearPMap.mem_domain_iff.mp hx
  filter_upwards [hlim.eventually_gt_atTop (3 * ‖y‖ / ε)] with i hi
  have hpos : 0 < |m i| := abs_pos.mpr (hm i)
  have h1 : ∀ z, ‖(m i * Complex.I) • hA.resolventI (hm i) z‖ ≤ ‖z‖ := fun z ↦ by
    rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hA.mul_norm_resolventI_le (hm i) z
  have h2 : ‖hA.resolventI (hm i) y‖ < ε / 3 := by
    refine lt_of_mul_lt_mul_left ((hA.mul_norm_resolventI_le (hm i) y).trans_lt ?_) hpos.le
    rw [div_lt_iff₀ hε] at hi
    linarith
  rw [hA.resolventI_apply_snd (hm i) hxy] at h2
  have h3 : (m i * Complex.I) • hA.resolventI (hm i) w - w =
      (m i * Complex.I) • hA.resolventI (hm i) (w - x) -
        (x - (m i * Complex.I) • hA.resolventI (hm i) x) - (w - x) := by
    rw [map_sub, smul_sub]
    abel
  rw [dist_eq_norm] at hwx ⊢
  rw [h3]
  refine (norm_sub_le _ _).trans_lt ?_
  have h4 := norm_sub_le ((m i * Complex.I) • hA.resolventI (hm i) (w - x))
    (x - (m i * Complex.I) • hA.resolventI (hm i) x)
  linarith [h1 (w - x)]

/-! ### Stone's theorem -/

/-- **The bounded approximation** `A_μ = (μ² / 2) ((A + i μ)⁻¹ + (A - i μ)⁻¹) = μ² A (A² + μ²)⁻¹`
of a self-adjoint operator. -/
def _root_.IsSelfAdjoint.boundedApprox : E →L[ℂ] E :=
  ((μ ^ 2 / 2 : ℝ) : ℂ) • (hA.resolventI hμ + hA.resolventI (neg_ne_zero.mpr hμ))

theorem _root_.IsSelfAdjoint.isSelfAdjoint_boundedApprox :
    IsSelfAdjoint (hA.boundedApprox hμ) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  have h1 := hA.inner_resolventI hμ x y
  have h2 := congrArg (starRingEnd ℂ) (hA.inner_resolventI hμ y x)
  rw [inner_conj_symm, inner_conj_symm] at h2
  simp only [IsSelfAdjoint.boundedApprox, ContinuousLinearMap.coe_coe, smul_apply, add_apply,
    inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, Complex.conj_ofReal]
  linear_combination ((μ ^ 2 / 2 : ℝ) : ℂ) * (h1 - h2)

theorem _root_.IsSelfAdjoint.commute_boundedApprox :
    Commute (hA.boundedApprox hμ) (hA.boundedApprox hν) :=
  .smul_right (.smul_left (.add_left
    (.add_right (hA.commute_resolventI _ _) (hA.commute_resolventI _ _))
    (.add_right (hA.commute_resolventI _ _) (hA.commute_resolventI _ _))) _) _

/-- `A_μ x → A x` for `x` in the domain, as `|μ| → ∞`. -/
theorem _root_.IsSelfAdjoint.tendsto_boundedApprox {ι : Type*} {l : Filter ι} {m : ι → ℝ}
    (hm : ∀ i, m i ≠ 0) (hlim : Tendsto (fun i ↦ |m i|) l atTop) {x y : E}
    (h : (x, y) ∈ A.graph) : Tendsto (fun i ↦ hA.boundedApprox (hm i) x) l (𝓝 y) := by
  have h1 := hA.tendsto_smul_resolventI hm hlim y
  have h2 := hA.tendsto_smul_resolventI (m := fun i ↦ -m i) (fun i ↦ neg_ne_zero.mpr (hm i))
    (by simpa only [abs_neg] using hlim) y
  have h3 := (h1.add h2).const_smul (2⁻¹ : ℂ)
  rw [← two_smul ℂ y, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h3
  refine h3.congr fun i ↦ ?_
  rw [hA.resolventI_apply_snd (hm i) h, hA.resolventI_apply_snd (neg_ne_zero.mpr (hm i)) h]
  simp only [IsSelfAdjoint.boundedApprox, smul_apply, add_apply, smul_sub, smul_add, smul_smul]
  have h4 := Complex.I_mul_I
  match_scalars
  · ring
  · linear_combination (-(m i : ℂ) ^ 2 / 2) * h4
  · linear_combination (-(m i : ℂ) ^ 2 / 2) * h4

/-- **Stone's theorem, existence**: a self-adjoint operator generates a strongly continuous unitary
group. -/
theorem _root_.IsSelfAdjoint.exists_unitaryFlow :
    ∃ V : UnitaryFlow E, ∀ x y, (x, y) ∈ A.graph → (x, -Complex.I • y) ∈ V.generatorGraph := by
  have hm : ∀ n : ℕ, (n + 1 : ℝ) ≠ 0 := fun n ↦ by positivity
  have hlim : Tendsto (fun n : ℕ ↦ |(n + 1 : ℝ)|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  set B : ℕ → E →L[ℂ] E := fun n ↦ hA.boundedApprox (hm n)
  have hB : ∀ n, IsSelfAdjoint (B n) := fun n ↦ hA.isSelfAdjoint_boundedApprox (hm n)
  set U : ℕ → UnitaryFlow E := fun n ↦ .ofBounded (B n) (hB n)
  have hBlim : ∀ x y, (x, y) ∈ A.graph → Tendsto (fun n ↦ B n x) atTop (𝓝 y) := fun x y h ↦
    hA.tendsto_boundedApprox hm hlim h
  -- the orbits of the vectors of the domain, then of all vectors, converge
  have h1 : ∀ t, ∀ x ∈ A.domain, CauchySeq fun n ↦ U n t x := fun t x hx ↦ by
    obtain ⟨y, hxy⟩ := LinearPMap.mem_domain_iff.mp hx
    have h2 := (hBlim x y hxy).cauchySeq
    rw [Metric.cauchySeq_iff] at h2 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h2 (ε / (|t| + 1)) (by positivity)
    refine ⟨N, fun m hmN n hn ↦ ?_⟩
    have h3 := hN m hmN n hn
    rw [dist_eq_norm] at h3 ⊢
    refine (UnitaryFlow.norm_ofBounded_sub_le (hB n) (hB m)
      (hA.commute_boundedApprox _ _) t x).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [norm_nonneg (B m x - B n x)]
  have h2 : ∀ t x, ∃ y, Tendsto (fun n ↦ U n t x) atTop (𝓝 y) := fun t x ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp (hA.dense_domain x) (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (h1 t a ha) (ε / 3) (by positivity)
    refine ⟨N, fun m hmN n hn ↦ ?_⟩
    have h3 := dist_triangle4 (U m t x) (U m t a) (U n t a) (U n t x)
    rw [(U m t).dist_map, (U n t).dist_map, dist_comm a x] at h3
    linarith [hN m hmN n hn]
  obtain ⟨V, hV⟩ := UnitaryFlow.exists_of_tendsto h2 hA.dense_domain fun x hx ↦ by
    obtain ⟨y, hxy⟩ := LinearPMap.mem_domain_iff.mp hx
    refine ⟨‖y‖ + 1, ((hBlim x y hxy).norm.eventually_le_const (lt_add_one ‖y‖)).mono
      fun n hn s t ↦ ?_⟩
    have h3 := UnitaryFlow.norm_apply_sub_apply_le
      (UnitaryFlow.mem_generatorGraph_ofBounded (B n) (hB n) x) s t
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
  exact ⟨V, fun x y hxy ↦ UnitaryFlow.mem_generatorGraph_of_tendsto hV
    (z := fun n ↦ (x, -Complex.I • B n x))
    (.of_forall fun n ↦ UnitaryFlow.mem_generatorGraph_ofBounded (B n) (hB n) x)
    (tendsto_const_nhds.prodMk_nhds ((hBlim x y hxy).const_smul _))⟩

/-- **A self-adjoint operator has no proper self-adjoint extension.** -/
theorem _root_.IsSelfAdjoint.eq_of_graph_le {A' : E →ₗ.[ℂ] E} (hA' : IsSelfAdjoint A')
    (h : A.graph ≤ A'.graph) : A = A' := by
  refine LinearPMap.eq_of_eq_graph (le_antisymm h fun p hp ↦ ?_)
  rw [hA.mem_graph_iff_inner]
  exact fun x y hxy ↦ hA'.mem_graph_iff_inner.mp hp x y (h hxy)

end Resolvent

namespace UnitaryFlow

variable [CompleteSpace E]

/-- **The unitary group `e^{-itA}`** of a self-adjoint operator `A`. -/
def ofSelfAdjoint {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) : UnitaryFlow E :=
  hA.exists_unitaryFlow.choose

/-- **Stone's theorem**: `A` is the generator of the group `e^{-itA}`. -/
@[simp]
theorem generator_ofSelfAdjoint {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) :
    (ofSelfAdjoint hA).generator = A :=
  (hA.eq_of_graph_le (isSelfAdjoint_generator _) fun p hp ↦ (mem_graph_generator _).mpr
    (hA.exists_unitaryFlow.choose_spec p.1 p.2 hp)).symm

theorem mem_generatorGraph_ofSelfAdjoint {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) {x y : E} :
    (x, -Complex.I • y) ∈ (ofSelfAdjoint hA).generatorGraph ↔ (x, y) ∈ A.graph := by
  rw [← mem_graph_generator, generator_ofSelfAdjoint]

@[simp]
theorem ofSelfAdjoint_generator (V : UnitaryFlow E) :
    ofSelfAdjoint V.isSelfAdjoint_generator = V :=
  generator_injective (generator_ofSelfAdjoint _)

/-- **Stone's theorem**: the strongly continuous unitary groups and the self-adjoint operators
correspond to each other. -/
def equivSelfAdjoint : UnitaryFlow E ≃ {A : E →ₗ.[ℂ] E // IsSelfAdjoint A} where
  toFun V := ⟨V.generator, V.isSelfAdjoint_generator⟩
  invFun A := ofSelfAdjoint A.property
  left_inv := ofSelfAdjoint_generator
  right_inv _ := Subtype.ext (generator_ofSelfAdjoint _)

/-- A unitary group whose generator extends the self-adjoint operator `A` is `e^{-itA}`. -/
theorem generator_eq_of_forall_mem {V : UnitaryFlow E} {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (h : ∀ x y, (x, y) ∈ A.graph → (x, -Complex.I • y) ∈ V.generatorGraph) : V.generator = A :=
  (hA.eq_of_graph_le V.isSelfAdjoint_generator fun p hp ↦ V.mem_graph_generator.mpr
    (h p.1 p.2 hp)).symm

end UnitaryFlow

/-! ### Essentially self-adjoint operators -/

section OperatorOn

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {J : M →ₗ[ℂ] E}
  {T : Module.End ℂ M} {V : UnitaryFlow E}

/-- A closed set that contains the graph of `T` contains the graph of its closure. -/
theorem forall_mem_graph_closure_operatorOn (hJ : DenseRange J)
    (hT : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ) {S : Set (E × E)} (hS : IsClosed S)
    (h : ∀ x, (J x, J (T x)) ∈ S) {p : E × E} (hp : p ∈ (operatorOn J T).closure.graph) :
    p ∈ S := by
  rw [← (isClosable_operatorOn hJ hT).graph_closure_eq_closure_graph,
    graph_operatorOn_of_symm hJ hT, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hp
  refine closure_minimal ?_ hS hp
  rintro _ ⟨x, rfl⟩
  exact h x

/-- An operator with a unitary group is symmetric. -/
theorem inner_symm_of_mem_generatorGraph
    (hV : ∀ x, (J x, -Complex.I • J (T x)) ∈ V.generatorGraph) (x y : M) :
    ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ :=
  V.inner_generator (V.mem_graph_generator.mpr (hV x)) (V.mem_graph_generator.mpr (hV y))

variable [CompleteSpace E] (hJ : DenseRange J) (h : IsSelfAdjoint (operatorOn J T).closure)
  (hV : ∀ x, (J x, -Complex.I • J (T x)) ∈ V.generatorGraph)
include hJ h hV

/-- **The generator is the closure**: if a unitary group solves the Schrödinger equation of `T` on
`M` and the closure of `T` is self-adjoint, then the closure is the generator. -/
theorem generator_eq_closure_operatorOn : V.generator = (operatorOn J T).closure :=
  V.generator_eq_of_forall_mem h fun _ _ hp ↦
    forall_mem_graph_closure_operatorOn hJ (inner_symm_of_mem_generatorGraph hV)
      (S := {p | (p.1, -Complex.I • p.2) ∈ V.generatorGraph})
      (V.isClosed_generatorGraph.preimage (by fun_prop)) hV hp

theorem mem_generatorGraph_iff_operatorOn (x y : E) :
    (x, -Complex.I • y) ∈ V.generatorGraph ↔ (x, y) ∈ (operatorOn J T).closure.graph := by
  rw [← V.mem_graph_generator, generator_eq_closure_operatorOn hJ h hV]

/-- **Commuting operators, on a core**: a bounded operator `B` with `B J = J B₀` for an operator
`B₀` that commutes with `T` commutes with the unitary group of `T`. -/
theorem apply_comm_of_operatorOn {B : E →L[ℂ] E} {B₀ : Module.End ℂ M}
    (hB : ∀ x, B (J x) = J (B₀ x)) (hc : Commute B₀ T) (t : ℝ) (x : E) :
    B (V t x) = V t (B x) := by
  have hg := generator_eq_closure_operatorOn hJ h hV
  refine UnitaryFlow.apply_comm_of_mapsTo (fun x v hx ↦ ?_) t x
  rw [V.mem_generatorGraph_iff_generator, hg] at hx
  have h1 : (B x, -Complex.I • B (Complex.I • v)) ∈ V.generatorGraph :=
    forall_mem_graph_closure_operatorOn hJ (inner_symm_of_mem_generatorGraph hV)
      (S := {p | (B p.1, -Complex.I • B p.2) ∈ V.generatorGraph})
      (V.isClosed_generatorGraph.preimage (by fun_prop)) (fun x ↦ by
        change (B (J x), -Complex.I • B (J (T x))) ∈ V.generatorGraph
        rw [hB, hB, ← mul_apply_eq_comp, hc.eq]
        exact hV (B₀ x)) hx
  rwa [map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h1

omit hV

/-- **The dynamics of an essentially self-adjoint operator**: if the closure of a symmetric operator
`T` on a dense range is self-adjoint, there is exactly one strongly continuous unitary group with
`d/dt V(t) (J x) = -i J (T x)` at `t = 0` for all `x` in `M`. -/
theorem existsUnique_unitaryFlow_operatorOn
    (hT : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ) :
    ∃! V : UnitaryFlow E, ∀ x, (J x, -Complex.I • J (T x)) ∈ V.generatorGraph := by
  refine ⟨.ofSelfAdjoint h, fun x ↦ (UnitaryFlow.mem_generatorGraph_ofSelfAdjoint h).mpr
    (mem_graph_closure_operatorOn hJ hT x), fun U hU ↦ ?_⟩
  refine UnitaryFlow.generator_injective ?_
  rw [UnitaryFlow.generator_ofSelfAdjoint, generator_eq_closure_operatorOn hJ h hU]

end OperatorOn

end ManyBody

end

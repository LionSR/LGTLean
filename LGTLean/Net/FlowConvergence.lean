/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.StoneTheorem

/-!
# Convergence of unitary groups from convergence of the generators on a core

Let `U_n` and `V` be strongly continuous unitary groups on a complex Hilbert space, with
self-adjoint generators `H_n` and `H` that may be unbounded and may have different domains. If `H_n
x → H x` for all `x` in a core of `H`, then `U_n(t) ψ → V(t) ψ` for every `ψ`, uniformly for `t` in
bounded intervals. The vectors of the core need not belong to the domains of the `H_n`: it suffices
that every `(x, H x)` is a limit of pairs `(x_n, H_n x_n)`
(`ManyBody.UnitaryFlow.tendstoUniformlyOn_of_graph`).

For the operators given on a space with dense image see `ManyBody.tendstoUniformlyOn_of_operatorOn`,
and for the truncations `p_n H p_n` of an operator on configurations `LGTLean/Net/CutoffFlow.lean`.

*Proof.* Let `R_n = (H_n + i)⁻¹` and `R = (H + i)⁻¹`. The convergence on a core gives `R_n → R`
strongly (`ManyBody.UnitaryFlow.tendsto_res`). Next,
```
d/ds (U_n(-s) R_n V(s) R ψ) = i U_n(-s) (R - R_n) V(s) ψ ,
```
and the right side tends to zero uniformly for `s` in a bounded interval, because the vectors
`V(s) ψ` form a compact set. Hence `U_n(t) χ → V(t) χ` for `χ = R² ψ`, and these vectors are dense.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ν : Type*} {l : Filter ν}

/-- **Strong convergence of bounded operators is uniform on compact curves**: if `S_n → S` strongly
and `‖S_n x‖ ≤ C ‖x‖`, then `S_n f(s) → S f(s)` locally uniformly in `s` for continuous `f`. -/
theorem tendstoLocallyUniformly_apply_comp {X : Type*} [TopologicalSpace X] {S : ν → E →L[ℂ] E}
    {S₀ : E →L[ℂ] E} {C : ℝ} (hC : ∀ n x, ‖S n x‖ ≤ C * ‖x‖)
    (h : ∀ x, Tendsto (fun n ↦ S n x) l (𝓝 (S₀ x))) {f : X → E} (hf : Continuous f) :
    TendstoLocallyUniformly (fun n s ↦ S n (f s)) (fun s ↦ S₀ (f s)) l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε s
  have h1 : ∀ᶠ s' in 𝓝 s, ‖f s' - f s‖ < ε / (3 * (|C| + 1)) := by
    have h2 := (hf.tendsto s).sub_const (f s)
    rw [sub_self] at h2
    simpa using h2.norm.eventually_lt_const (by rw [norm_zero]; positivity)
  have h2 : ∀ᶠ s' in 𝓝 s, dist (S₀ (f s')) (S₀ (f s)) < ε / 3 :=
    Metric.tendsto_nhds.mp ((S₀.continuous.comp hf).tendsto s) _ (by positivity)
  refine ⟨_, h1.and h2, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (h (f s)) (ε / 3) (by positivity)] with n hn s' hs'
  have h3 : dist (S n (f s')) (S n (f s)) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    refine ((hC n _).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans
      (lt_add_one |C|).le) (norm_nonneg _))).trans_lt ?_
    have h4 := mul_lt_mul_of_pos_left hs'.1 (show 0 < |C| + 1 by positivity)
    refine h4.trans_eq ?_
    field_simp
  have h4 := dist_triangle4 (S₀ (f s')) (S₀ (f s)) (S n (f s)) (S n (f s'))
  rw [dist_comm (S₀ (f s)), dist_comm (S n (f s)) (S n (f s'))] at h4
  linarith [hs'.2]

namespace UnitaryFlow

variable [CompleteSpace E] {V : UnitaryFlow E} {U : ν → UnitaryFlow E}

/-- The resolvent `(H + i)⁻¹` of the generator. -/
def res (V : UnitaryFlow E) : E →L[ℂ] E := V.isSelfAdjoint_generator.resolventI one_ne_zero

theorem norm_res_le (V : UnitaryFlow E) (w : E) : ‖V.res w‖ ≤ ‖w‖ := by
  have h := V.isSelfAdjoint_generator.mul_norm_resolventI_le one_ne_zero w
  rw [abs_one, one_mul] at h
  exact h

/-- `d/dt V(t) R w = -i H R w = -i w - R w` at `t = 0`. -/
theorem res_mem_generatorGraph (V : UnitaryFlow E) (w : E) :
    (V.res w, -Complex.I • w - V.res w) ∈ V.generatorGraph := by
  have h := V.mem_graph_generator.mp
    (V.isSelfAdjoint_generator.resolventI_mem_graph one_ne_zero w)
  rw [Complex.ofReal_one, one_mul, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
    one_smul] at h
  exact h

theorem res_apply {x v : E} (h : (x, v) ∈ V.generatorGraph) :
    V.res (Complex.I • (v + x)) = x := by
  have h1 := V.isSelfAdjoint_generator.resolventI_apply_add one_ne_zero
    (V.mem_generatorGraph_iff_generator.mp h)
  rwa [Complex.ofReal_one, one_mul, ← smul_add] at h1

theorem res_apply_comm (V : UnitaryFlow E) (t : ℝ) (x : E) : V.res (V t x) = V t (V.res x) :=
  apply_comm_of_mapsTo (fun x v hx ↦ by
    rw [mem_generatorGraph_iff_generator] at hx ⊢
    rw [← map_smul]
    exact V.isSelfAdjoint_generator.resolventI_mapsTo one_ne_zero hx) t x

theorem denseRange_res (V : UnitaryFlow E) : DenseRange V.res := by
  refine V.dense_domain_generator.mono fun x hx ↦ ?_
  obtain ⟨y, hxy⟩ := LinearPMap.mem_domain_iff.mp hx
  exact ⟨_, V.isSelfAdjoint_generator.resolventI_apply_add one_ne_zero hxy⟩

/-- **The resolvents converge** if the graph of `H` lies in the closure of a set of pairs that are
limits of pairs of the graphs of the `H_n`. -/
theorem tendsto_res {K : Set (E × E)} (hK : ∀ z ∈ V.generatorGraph, z ∈ closure K)
    (h : ∀ z ∈ K, ∃ u : ν → E × E, (∀ᶠ n in l, u n ∈ (U n).generatorGraph) ∧
      Tendsto u l (𝓝 z)) (w : E) : Tendsto (fun n ↦ (U n).res w) l (𝓝 (V.res w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set z : E × E := (V.res w, -Complex.I • w - V.res w) with hz
  obtain ⟨z', hz', hzz'⟩ := Metric.mem_closure_iff.mp (hK z (V.res_mem_generatorGraph w)) (ε / 6)
    (by positivity)
  obtain ⟨u, hu, hlim⟩ := h z' hz'
  filter_upwards [hu, Metric.tendsto_nhds.mp hlim (ε / 6) (by positivity)] with n hn hun
  have h1 : dist (u n) z < ε / 3 := by
    have := dist_triangle_right (u n) z z'
    linarith
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h1
  have h2 := (U n).norm_res_le (w - Complex.I • ((u n).2 + (u n).1))
  rw [map_sub, res_apply hn] at h2
  have h3 : w - Complex.I • ((u n).2 + (u n).1) =
      -(Complex.I • (((u n).2 - z.2) + ((u n).1 - z.1))) := by
    rw [hz]
    simp only [smul_add, smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    abel
  rw [h3, norm_neg, norm_smul, Complex.norm_I, one_mul] at h2
  rw [dist_eq_norm]
  have h4 := norm_add_le ((U n).res w - (u n).1) ((u n).1 - z.1)
  rw [sub_add_sub_cancel] at h4
  have h5 := norm_add_le ((u n).2 - z.2) ((u n).1 - z.1)
  change ‖(U n).res w - z.1‖ < ε
  linarith [h1.1, h1.2]

/-- The comparison of two groups on the range of a resolvent. -/
private theorem norm_res_apply_sub_le {W : UnitaryFlow E} {T δ : ℝ} {ψ : E}
    (hδ : ∀ s ∈ Set.Icc (-T) T, ‖W.res (V s ψ) - V.res (V s ψ)‖ ≤ δ) {t : ℝ}
    (ht : t ∈ Set.Icc (-T) T) :
    ‖W.res (V t (V.res ψ)) - W t (W.res (V.res ψ))‖ ≤ δ * |t| := by
  have hT : (0 : ℝ) ∈ Set.Icc (-T) T := by
    have := ht.1.trans ht.2
    constructor <;> linarith
  have hd : ∀ s : ℝ, HasDerivAt (fun s ↦ W (-1 * s) (W.res (V s (V.res ψ))))
      (W (-1 * s) (Complex.I • (V.res (V s ψ) - W.res (V s ψ)))) s := fun s ↦ by
    have h1 := (W.res.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_of_mem (V.res_mem_generatorGraph ψ) s)
    refine (hasDerivAt_apply_comp h1 (W.res_mem_generatorGraph _) (-1)).congr_deriv ?_
    congr 1
    change (-1 : ℝ) • (-Complex.I • V s (V.res ψ) - W.res (V s (V.res ψ))) +
      W.res (V s (-Complex.I • ψ - V.res ψ)) = _
    simp only [map_sub, map_neg, map_smul, V.res_apply_comm, smul_sub, neg_smul, one_smul]
    abel
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := t)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (C := δ) (fun s hs ↦ by
      rw [(W _).norm_map, norm_smul, Complex.norm_I, one_mul, norm_sub_rev]
      exact hδ s hs) (convex_Icc (-T) T) hT ht
  simp only [neg_one_mul, neg_zero, W.map_zero, V.map_zero, sub_zero, Real.norm_eq_abs] at h1
  rw [← (W (-t)).norm_map, map_sub, W.neg_apply_apply]
  exact h1

/-- **The groups converge if the resolvents converge**: if `(H_n + i)⁻¹ → (H + i)⁻¹` strongly, then
`U_n(t) ψ → V(t) ψ` uniformly for `|t| ≤ T`. -/
theorem tendstoUniformlyOn_of_res (h : ∀ w, Tendsto (fun n ↦ (U n).res w) l (𝓝 (V.res w)))
    (ψ : E) (T : ℝ) :
    TendstoUniformlyOn (fun n t ↦ U n t ψ) (fun t ↦ V t ψ) l (Set.Icc (-T) T) := by
  -- uniform convergence of the resolvents on an orbit
  have h1 : ∀ φ, ∀ ε > 0, ∀ᶠ n in l, ∀ s ∈ Set.Icc (-T) T,
      ‖(U n).res (V s φ) - V.res (V s φ)‖ < ε := fun φ ε hε ↦ by
    have h2 : TendstoUniformlyOn (fun n s ↦ (U n).res (V s φ)) (fun s ↦ V.res (V s φ)) l
        (Set.Icc (-T) T) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      (tendstoLocallyUniformly_apply_comp (S := fun n ↦ (U n).res) (S₀ := V.res) (C := 1)
        (fun n x ↦ by rw [one_mul]; exact (U n).norm_res_le x) h
        (V.continuous φ)).tendstoLocallyUniformlyOn
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h2 ε hε] with n hn s hs
    rw [← dist_eq_norm, dist_comm]
    exact hn s hs
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- the vectors `R² φ` are dense
  obtain ⟨φ, hφ⟩ := (V.denseRange_res.comp V.denseRange_res V.res.continuous).exists_dist_lt ψ
    (show 0 < ε / 6 by positivity)
  set χ := V.res φ with hχ
  filter_upwards [h1 φ (ε / (6 * (|T| + 1))) (by positivity), h1 χ (ε / 6) (by positivity)]
    with n hn hn' t ht
  have h0 : (0 : ℝ) ∈ Set.Icc (-T) T := by
    have := ht.1.trans ht.2
    constructor <;> linarith
  have htT : |t| ≤ |T| := (abs_le.mpr ht).trans (le_abs_self T)
  have h2 := norm_res_apply_sub_le (W := U n) (fun s hs ↦ (hn s hs).le) ht
  have h3 : ε / (6 * (|T| + 1)) * |t| ≤ ε / 6 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg T, abs_nonneg t]
  have h4 := hn' t ht
  have h5 := hn' 0 h0
  rw [V.map_zero, ← (U n t).norm_map, map_sub] at h5
  rw [V.res_apply_comm] at h4
  have h6 : ‖V t (V.res χ) - U n t (V.res χ)‖ < ε / 2 := by
    have h7 : V t (V.res χ) - U n t (V.res χ) =
        -((U n).res (V t χ) - V t (V.res χ)) + ((U n).res (V t χ) - U n t ((U n).res χ)) +
          (U n t ((U n).res χ) - U n t (V.res χ)) := by abel
    rw [h7]
    refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans_lt ?_
    rw [norm_neg]
    linarith
  have h7 := dist_triangle4 (V t ψ) (V t (V.res χ)) (U n t (V.res χ)) (U n t ψ)
  rw [(V t).dist_map, (U n t).dist_map, dist_comm (V.res χ) ψ, dist_eq_norm (V t (V.res χ))] at h7
  change dist ψ (V.res χ) < _ at hφ
  linarith

/-- **Convergence of the generators on a core gives convergence of the groups.** Let `U_n` and `V`
be strongly continuous unitary groups, and let the graph of the generator of `V` lie in the closure
of a set `K` of pairs that are limits of pairs of the graphs of the generators of the `U_n`. Then
`U_n(t) ψ → V(t) ψ` for every `ψ`, uniformly for `|t| ≤ T`. -/
theorem tendstoUniformlyOn_of_graph {K : Set (E × E)}
    (hK : ∀ z ∈ V.generatorGraph, z ∈ closure K)
    (h : ∀ z ∈ K, ∃ u : ν → E × E, (∀ᶠ n in l, u n ∈ (U n).generatorGraph) ∧
      Tendsto u l (𝓝 z)) (ψ : E) (T : ℝ) :
    TendstoUniformlyOn (fun n t ↦ U n t ψ) (fun t ↦ V t ψ) l (Set.Icc (-T) T) :=
  tendstoUniformlyOn_of_res (tendsto_res hK h) ψ T

end UnitaryFlow

/-! ### Essentially self-adjoint operators -/

section OperatorOn

variable [CompleteSpace E] {M : Type*} [AddCommGroup M] [Module ℂ M] {J : M →ₗ[ℂ] E}
  {T : Module.End ℂ M} {V : UnitaryFlow E} {U : ν → UnitaryFlow E}

/-- **Convergence on a core, for operators on a dense range**: let the closure of `T` be
self-adjoint with the group `V`, and let every `J x` finally be in the domain of the generators
`H_n` of the groups `U_n`, with `H_n J x → J T x`. Then `U_n(t) ψ → V(t) ψ` for every `ψ`, uniformly
for `|t| ≤ T₀`. -/
theorem tendstoUniformlyOn_of_operatorOn (hJ : DenseRange J)
    (h : IsSelfAdjoint (operatorOn J T).closure)
    (hV : ∀ x, (J x, -Complex.I • J (T x)) ∈ V.generatorGraph) {y : ν → M → E}
    (hU : ∀ x, ∀ᶠ n in l, (J x, -Complex.I • y n x) ∈ (U n).generatorGraph)
    (hy : ∀ x, Tendsto (fun n ↦ y n x) l (𝓝 (J (T x)))) (ψ : E) (T₀ : ℝ) :
    TendstoUniformlyOn (fun n t ↦ U n t ψ) (fun t ↦ V t ψ) l (Set.Icc (-T₀) T₀) := by
  refine UnitaryFlow.tendstoUniformlyOn_of_graph
    (K := Set.range fun x ↦ (J x, -Complex.I • J (T x))) (fun z hz ↦ ?_) ?_ ψ T₀
  · obtain ⟨x, v⟩ := z
    rw [V.mem_generatorGraph_iff_generator, generator_eq_closure_operatorOn hJ h hV] at hz
    have h1 := forall_mem_graph_closure_operatorOn hJ (inner_symm_of_mem_generatorGraph hV)
      (S := {p | (p.1, -Complex.I • p.2) ∈ closure (Set.range fun x ↦
        (J x, -Complex.I • J (T x)))})
      (isClosed_closure.preimage (by fun_prop)) (fun x ↦ subset_closure ⟨x, rfl⟩) hz
    change (x, -Complex.I • Complex.I • v) ∈ closure _ at h1
    rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h1
  · rintro _ ⟨x, rfl⟩
    exact ⟨fun n ↦ (J x, -Complex.I • y n x), hU x,
      tendsto_const_nhds.prodMk_nhds ((hy x).const_smul _)⟩

end OperatorOn

end ManyBody

end

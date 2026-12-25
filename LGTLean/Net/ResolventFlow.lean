/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CompactResolvent
import LGTLean.Net.Leakage.Generator
import LGTLean.Net.ProductFormula.GeneratorGraph

/-!
# The unitary group of an operator with compact resolvent

Let `T` be an operator on a vector space `M`, sent by a linear map `J` to a dense subspace of a
Hilbert space, and let `T` have a compact resolvent (`ManyBody.IsCompactResolvent`). The closure `H`
of `J x ↦ J T x` is self-adjoint with an orthonormal basis of eigenvectors `v_k`, `H v_k = m_k v_k`.

* `H` generates a strongly continuous unitary group `V t = e^{-itH}`: the graph of its generator is
  `{(x, -i y) | (x, y) ∈ graph H}`
  (`ManyBody.IsCompactResolvent.exists_unitaryFlow`).
* The Schrödinger equation on the image of `M` determines the group: exactly one strongly
  continuous unitary group satisfies `d/dt V t (J x) = -i J (T x)` at `t = 0` for every `x` in `M`
  (`ManyBody.IsCompactResolvent.existsUnique_unitaryFlow`), and its generator is `-iH`
  (`ManyBody.IsCompactResolvent.mem_generatorGraph_iff`).
* In an eigenbasis, `V t` is the multiplication by the phases `e^{-i t m_k}`
  (`ManyBody.IsCompactResolvent.repr_flow_apply`); a vector `x` with `H x = m x` goes to
  `e^{-itm} x`, in every such group (`ManyBody.UnitaryFlow.apply_eq_of_smul_mem`).

The group is the group of phases of `LGTLean/Net/Leakage/Generator.lean` in the coordinates of a
Hilbert basis (`ManyBody.UnitaryFlow.ofHilbertBasis`). This connects the spectral theory of
`LGTLean/Net/CompactResolvent.lean` with the evolutions of `LGTLean/Net/Leakage` and
`LGTLean/Net/ProductFormula`, which are stated for the groups.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

namespace UnitaryFlow

/-- **Stationary states**: an eigenvector of the generator is multiplied by a phase. -/
theorem apply_eq_of_smul_mem {V : UnitaryFlow 𝓗} {x : 𝓗} {m : ℝ}
    (h : (x, -Complex.I • ((m : ℂ) • x)) ∈ V.generatorGraph) (t : ℝ) :
    V t x = Complex.exp ((-(t * m) : ℝ) * Complex.I) • x := by
  have hexp : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp ((s * m : ℝ) * Complex.I))
      (Complex.exp ((s * m : ℝ) * Complex.I) * (m * Complex.I)) s := fun s ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((s * m : ℝ) : ℂ) * Complex.I) (m * Complex.I) s := by
      have := ((hasDerivAt_id s).mul_const m).ofReal_comp.mul_const Complex.I
      simpa using this
    exact h1.cexp
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ ↦ Complex.exp ((s * m : ℝ) * Complex.I) • V s x) 0 s := fun s ↦ by
    have h1 := (hexp s).smul (hasDerivAt_of_mem h s)
    convert h1 using 1
    simp only [map_smul, smul_smul, ← add_smul]
    rw [show Complex.exp ((s * m : ℝ) * Complex.I) * (-Complex.I * m) +
      Complex.exp ((s * m : ℝ) * Complex.I) * (m * Complex.I) = 0 by ring, zero_smul]
  have h1 := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul, V.map_zero] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, ← Complex.exp_add]
  simp

variable {η : Type*} (v : HilbertBasis η ℂ 𝓗) (m : η → ℝ)

/-- **The unitary group that multiplies the vectors `v_k` of a Hilbert basis by `e^{-i t m_k}`.** -/
def ofHilbertBasis : UnitaryFlow 𝓗 where
  toFun t := v.repr.symm.toLinearIsometry.comp
    ((diagonalFlow m t).comp v.repr.toLinearIsometry)
  map_zero' x := by simp
  map_add' s t x := by simp [UnitaryFlow.map_add]
  continuous' x := v.repr.symm.continuous.comp ((diagonalFlow m).continuous (v.repr x))

/-- The coordinates of the evolved vector. -/
theorem repr_ofHilbertBasis_apply (t : ℝ) (x : 𝓗) (k : η) :
    v.repr (ofHilbertBasis v m t x) k =
      Complex.exp ((-(t * m k) : ℝ) * Complex.I) * v.repr x k := by
  change v.repr (v.repr.symm (diagonalFlow m t (v.repr x))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply, diagonalFlow_apply]

theorem ofHilbertBasis_apply_self (t : ℝ) (k : η) :
    ofHilbertBasis v m t (v k) = Complex.exp ((-(t * m k) : ℝ) * Complex.I) • v k := by
  classical
  refine v.repr.injective (lp.ext (funext fun j ↦ ?_))
  rw [repr_ofHilbertBasis_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v.repr_self]
  by_cases h : j = k
  · rw [h]
  · rw [lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]

private theorem hasDerivAt_phase (m : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((-(t * m) : ℝ) * Complex.I)) (-Complex.I * m) 0 := by
  have h2 : HasDerivAt (fun t : ℝ ↦ -(t * m)) (-(1 * m)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const m).neg
  have h3 := (h2.ofReal_comp.mul_const Complex.I).cexp
  convert h3 using 1
  simp
  ring

/-- **The generator is diagonal**: `(x, -i y)` is in its graph exactly when `y_k = m_k x_k` for the
coordinates in the Hilbert basis. -/
theorem mem_generatorGraph_ofHilbertBasis_iff [CompleteSpace 𝓗] (x y : 𝓗) :
    (x, -Complex.I • y) ∈ (ofHilbertBasis v m).generatorGraph ↔
      ∀ k, v.repr y k = m k * v.repr x k := by
  constructor
  · intro h k
    -- compare the derivatives of the `k`-th coordinate
    have h1 := ((innerSL ℂ (v k)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((mem_generatorGraph _).1 h)
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((-(t * m k) : ℝ) * Complex.I) * v.repr x k)
        (-Complex.I * m k * v.repr x k) 0 := by
      simpa using (hasDerivAt_phase (m k)).mul_const (v.repr x k)
    have h4 := HasDerivAt.unique h1 (h2.congr_of_eventuallyEq (.of_forall fun t ↦ by
      exact (v.repr_apply_apply _ k).symm.trans (repr_ofHilbertBasis_apply v m t x k)))
    change ⟪v k, -Complex.I • y⟫_ℂ = _ at h4
    rw [inner_smul_right, ← v.repr_apply_apply, mul_assoc] at h4
    exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h4
  · intro h
    have hv : ∀ k, (v k, -Complex.I • ((m k : ℂ) • v k)) ∈
        (ofHilbertBasis v m).generatorGraph := fun k ↦ by
      rw [mem_generatorGraph]
      simp only [ofHilbertBasis_apply_self, smul_smul]
      refine HasDerivAt.smul_const ?_ _
      exact hasDerivAt_phase (m k)
    have hx := v.hasSum_repr x
    have hy := (v.hasSum_repr y).const_smul (-Complex.I)
    refine (isClosed_generatorGraph (ofHilbertBasis v m)).mem_of_tendsto (hx.prodMk hy)
      (.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have h1 := (ofHilbertBasis v m).generatorGraph.smul_mem (v.repr x k) (hv k)
    convert h1 using 1
    refine Prod.ext rfl ?_
    simp only [h, Prod.smul_mk, smul_smul]
    congr 1
    ring

end UnitaryFlow

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

namespace IsCompactResolvent

/-- **Change of the space**: a compact resolvent is transported by a linear equivalence of the
vector spaces and a unitary map of the Hilbert spaces. -/
theorem congr {𝓗' : Type*} [NormedAddCommGroup 𝓗'] [InnerProductSpace ℂ 𝓗'] {M' : Type*}
    [AddCommGroup M'] [Module ℂ M'] {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {s : ℝ} {R : 𝓗 →L[ℂ] 𝓗}
    (h : IsCompactResolvent J T s R) (e : M ≃ₗ[ℂ] M') (W : 𝓗 ≃ₗᵢ[ℂ] 𝓗') {J' : M' →ₗ[ℂ] 𝓗'}
    {T' : Module.End ℂ M'} (hJ : ∀ x, J' (e x) = W (J x)) (hT : ∀ x, T' (e x) = e (T x)) :
    IsCompactResolvent J' T' s
      ((W.toContinuousLinearEquiv : 𝓗 →L[ℂ] 𝓗').comp
        (R.comp (W.symm.toContinuousLinearEquiv : 𝓗' →L[ℂ] 𝓗))) where
  isCompactOperator := (h.isCompactOperator.comp_clm _).clm_comp _
  isSymmetric x y := by
    change ⟪W (R (W.symm x)), y⟫_ℂ = ⟪x, W (R (W.symm y))⟫_ℂ
    rw [← W.symm.inner_map_map (W _) y, W.symm_apply_apply, h.inner_apply,
      ← W.inner_map_map (W.symm x), W.apply_symm_apply]
  re_inner_nonneg y := by
    change 0 ≤ (⟪y, W (R (W.symm y))⟫_ℂ).re
    rw [← W.symm.inner_map_map y, W.symm_apply_apply]
    exact h.re_inner_nonneg _
  apply_add x := by
    obtain ⟨x, rfl⟩ := e.surjective x
    change W (R (W.symm _)) = _
    rw [hT, hJ, hJ, ← map_smul, ← map_add, W.symm_apply_apply, h.apply_add]
  denseRange_embedding := by
    have h1 : (J' : M' → 𝓗') = W ∘ J ∘ e.symm := funext fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← hJ, e.apply_symm_apply]
    rw [h1]
    rw [DenseRange, Set.range_comp, e.symm.surjective.range_comp]
    exact W.surjective.denseRange.dense_image W.continuous h.denseRange_embedding
  denseRange_add := by
    have h1 : (fun x ↦ J' (T' x) + (s : ℂ) • J' x) =
        W ∘ (fun x ↦ J (T x) + (s : ℂ) • J x) ∘ e.symm := funext fun x ↦ by
      obtain ⟨x, rfl⟩ := e.surjective x
      simp only [Function.comp_apply, e.symm_apply_apply, hT, hJ, map_add, map_smul]
    rw [h1, DenseRange, Set.range_comp, e.symm.surjective.range_comp]
    exact W.surjective.denseRange.dense_image W.continuous h.denseRange_add

variable {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {s : ℝ} {R : 𝓗 →L[ℂ] 𝓗}
  (h : IsCompactResolvent J T s R)

include h

/-- **The closure in a basis of eigenvectors** `H v_k = m_k v_k` is the multiplication by `m_k`. -/
theorem mem_graph_closure_iff_repr {η : Type*} (v : HilbertBasis η ℂ 𝓗) {m : η → ℝ}
    (hv : ∀ k, (v k, (m k : ℂ) • v k) ∈ (operatorOn J T).closure.graph) (x y : 𝓗) :
    (x, y) ∈ (operatorOn J T).closure.graph ↔ ∀ k, v.repr y k = m k * v.repr x k := by
  constructor
  · intro hxy k
    have h1 := h.inner_symm_of_mem_graph (hv k) hxy
    rw [inner_smul_left, Complex.conj_ofReal] at h1
    rw [v.repr_apply_apply, v.repr_apply_apply, h1]
  · intro hxy
    rw [h.mem_graph_closure_iff]
    refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
    have h1 := h.mem_graph_closure_iff.1 (hv k)
    rw [← add_smul, map_smul] at h1
    have hc : (m k : ℂ) + s ≠ 0 := fun hc ↦ v.orthonormal.ne_zero k (by
      rw [← h1, hc, zero_smul])
    refine mul_left_cancel₀ hc ?_
    rw [v.repr_apply_apply, v.repr_apply_apply, ← h.inner_apply]
    have h2 : ((m k : ℂ) + s) * ⟪R (v k), y + (s : ℂ) • x⟫_ℂ =
        ⟪((m k : ℂ) + s) • R (v k), y + (s : ℂ) • x⟫_ℂ := by
      rw [inner_smul_left, map_add, Complex.conj_ofReal, Complex.conj_ofReal]
    have h3 := hxy k
    rw [v.repr_apply_apply, v.repr_apply_apply] at h3
    rw [h2, h1, inner_add_right, inner_smul_right, h3, add_mul]

/-- **An operator with compact resolvent generates a unitary group** `e^{-itH}`: the graph of the
generator is that of `-iH`, for the closure `H` of the operator. -/
theorem exists_unitaryFlow [CompleteSpace 𝓗] :
    ∃ V : UnitaryFlow 𝓗, ∀ x y,
      (x, -Complex.I • y) ∈ V.generatorGraph ↔ (x, y) ∈ (operatorOn J T).closure.graph := by
  obtain ⟨η, v, r, hr, hv, -⟩ := h.exists_hilbertBasis_resolvent
  refine ⟨.ofHilbertBasis v fun k ↦ (r k)⁻¹ - s, fun x y ↦ ?_⟩
  rw [UnitaryFlow.mem_generatorGraph_ofHilbertBasis_iff, h.mem_graph_closure_iff_repr v
    fun k ↦ h.mem_graph_of_apply_eq (hr k).ne' (hv k)]

/-- A unitary group that solves the Schrödinger equation of `T` on `M` has the closure of `T` in
its generator. -/
theorem mem_generatorGraph_of_mem_closure [CompleteSpace 𝓗] {V : UnitaryFlow 𝓗}
    (hV : ∀ x, (J x, -Complex.I • J (T x)) ∈ V.generatorGraph) {x y : 𝓗}
    (hxy : (x, y) ∈ (operatorOn J T).closure.graph) : (x, -Complex.I • y) ∈ V.generatorGraph := by
  have hcl : IsClosed {p : 𝓗 × 𝓗 | (p.1, -Complex.I • p.2) ∈ V.generatorGraph} :=
    V.isClosed_generatorGraph.preimage (by fun_prop : Continuous fun p : 𝓗 × 𝓗 ↦
      (p.1, -Complex.I • p.2))
  rw [← h.isClosable.graph_closure_eq_closure_graph, h.graph_operatorOn, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe] at hxy
  refine closure_minimal ?_ hcl hxy
  rintro _ ⟨z, rfl⟩
  exact hV z

/-- **The Schrödinger equation on `M` determines the unitary group**: there is exactly one strongly
continuous unitary group with `d/dt V t (J x) = -i J (T x)` at `t = 0` for all `x` in `M`. -/
theorem existsUnique_unitaryFlow [CompleteSpace 𝓗] :
    ∃! V : UnitaryFlow 𝓗, ∀ x, (J x, -Complex.I • J (T x)) ∈ V.generatorGraph := by
  obtain ⟨V, hV⟩ := h.exists_unitaryFlow
  refine ⟨V, fun x ↦ (hV _ _).2 (h.embedding_mem_graph x), fun W hW ↦ ?_⟩
  obtain ⟨η, v, r, hr, hv, -⟩ := h.exists_hilbertBasis_resolvent
  refine UnitaryFlow.ext fun t x ↦ ?_
  have key : ∀ k, W t (v k) = V t (v k) := fun k ↦ by
    have h1 := h.mem_graph_of_apply_eq (hr k).ne' (hv k)
    rw [UnitaryFlow.apply_eq_of_smul_mem (h.mem_generatorGraph_of_mem_closure hW h1),
      UnitaryFlow.apply_eq_of_smul_mem ((hV _ _).2 h1)]
  have h2 := (v.hasSum_repr x).mapL (W t).toContinuousLinearMap
  have h3 := (v.hasSum_repr x).mapL (V t).toContinuousLinearMap
  simp only [LinearIsometry.coe_toContinuousLinearMap, map_smul, key] at h2 h3
  exact h2.unique h3

/-- **The generator of the group of the Schrödinger equation on `M` is `-iH`**, for the closure `H`
of the operator. In particular `M` is a core. -/
theorem mem_generatorGraph_iff [CompleteSpace 𝓗] {V : UnitaryFlow 𝓗}
    (hV : ∀ x, (J x, -Complex.I • J (T x)) ∈ V.generatorGraph) (x y : 𝓗) :
    (x, -Complex.I • y) ∈ V.generatorGraph ↔ (x, y) ∈ (operatorOn J T).closure.graph := by
  obtain ⟨W, hW⟩ := h.exists_unitaryFlow
  rw [h.existsUnique_unitaryFlow.unique hV fun x ↦ (hW _ _).2 (h.embedding_mem_graph x), hW]

/-- **The group in a basis of eigenvectors** `H v_k = m_k v_k` is the multiplication by the phases
`e^{-i t m_k}`. -/
theorem repr_flow_apply [CompleteSpace 𝓗] {V : UnitaryFlow 𝓗}
    (hV : ∀ x, (J x, -Complex.I • J (T x)) ∈ V.generatorGraph) {η : Type*}
    (v : HilbertBasis η ℂ 𝓗) {m : η → ℝ}
    (hv : ∀ k, (v k, (m k : ℂ) • v k) ∈ (operatorOn J T).closure.graph) (t : ℝ) (x : 𝓗) (k : η) :
    v.repr (V t x) k = Complex.exp ((-(t * m k) : ℝ) * Complex.I) * v.repr x k := by
  have h1 : V = .ofHilbertBasis v m := h.existsUnique_unitaryFlow.unique hV fun x ↦ by
    rw [UnitaryFlow.mem_generatorGraph_ofHilbertBasis_iff, ← h.mem_graph_closure_iff_repr v hv]
    exact h.embedding_mem_graph x
  rw [h1, UnitaryFlow.repr_ofHilbertBasis_apply]

end IsCompactResolvent

end ManyBody

end

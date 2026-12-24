/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxValue
import LGTLean.Net.ResolventFlow

/-!
# Unitary equivalence of operators given on algebraic states

Two models of the same theory are related by a linear equivalence `e : M ≃ M'` of their spaces of
algebraic states that carries the operator `T` into `T'` and an orthonormal basis into an
orthonormal basis. This file proves that everything defined from the operator and the inner product
then agrees:

* the Rayleigh bounds and the min–max values on every subspace
  (`ManyBody.minMaxBoundsOn_map`, `ManyBody.minMaxValueOn_map`);
* the Hilbert spaces: an equivalence that preserves the inner products of two dense embeddings
  extends to a unitary map (`ManyBody.exists_unitary_of_inner`), and it carries the closure of the
  first operator into the closure of the second
  (`ManyBody.IsCompactResolvent.mem_graph_closure_map_iff`, `ManyBody.exists_unitary_closure`).

No gauge theory is mentioned; the file moves to QICLean with `LGTLean/Net/MinMaxValue.lean`.
-/

open LGT
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {M M' κ : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

/-- A linear equivalence preserves the inner products in which a basis and its image are
orthonormal. -/
theorem basisInner_map (b : Module.Basis κ ℂ M) (e : M ≃ₗ[ℂ] M') (x y : M) :
    basisInner (b.map e) (e x) (e y) = basisInner b x y := by
  simp [basisInner]

variable {b : Module.Basis κ ℂ M} {e : M ≃ₗ[ℂ] M'} {T : Module.End ℂ M} {T' : Module.End ℂ M'}

/-- **The Rayleigh bounds are transported by an equivalence that intertwines the operators.** -/
theorem minMaxBoundsOn_map (he : ∀ x, T' (e x) = e (T x)) (L : Submodule ℂ M) (k : ℕ) :
    minMaxBoundsOn (b.map e) T' (L.map (e : M →ₗ[ℂ] M')) k = minMaxBoundsOn b T L k := by
  ext r
  constructor
  · rintro ⟨W, hW, hk, h⟩
    refine ⟨W.map (e.symm : M' →ₗ[ℂ] M), ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hW hy
      simpa using hx
    · rw [← hk]
      exact LinearEquiv.finrank_map_eq e.symm W
    · rintro _ ⟨y, hy, rfl⟩
      have h1 := h y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [he, basisInner_map, basisInner_map] at h1
      simpa using h1
  · rintro ⟨W, hW, hk, h⟩
    refine ⟨W.map (e : M →ₗ[ℂ] M'), Submodule.map_mono hW, ?_, ?_⟩
    · rw [← hk]
      exact LinearEquiv.finrank_map_eq e W
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := h x hx
      rw [← basisInner_map b e, ← basisInner_map b e, ← he] at h1
      exact h1

/-- **The min–max values are transported by an equivalence that intertwines the operators.** -/
theorem minMaxValueOn_map (he : ∀ x, T' (e x) = e (T x)) (L : Submodule ℂ M) (k : ℕ) :
    minMaxValueOn (b.map e) T' (L.map (e : M →ₗ[ℂ] M')) k = minMaxValueOn b T L k := by
  rw [minMaxValueOn, minMaxBoundsOn_map he, minMaxValueOn]

variable {𝓗 𝓗' : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℂ 𝓗'] [CompleteSpace 𝓗']

/-- **An equivalence that preserves the inner products of two dense embeddings extends to a unitary
map of the Hilbert spaces.** -/
theorem exists_unitary_of_inner {J : M →ₗ[ℂ] 𝓗} {J' : M' →ₗ[ℂ] 𝓗'} (hJ : DenseRange J)
    (hJ' : DenseRange J') (e : M ≃ₗ[ℂ] M') (h : ∀ x y, ⟪J' (e x), J' (e y)⟫_ℂ = ⟪J x, J y⟫_ℂ) :
    ∃ W : 𝓗 ≃ₗᵢ[ℂ] 𝓗', ∀ x, W (J x) = J' (e x) := by
  have hn : ∀ x, ‖J' (e x)‖ = ‖J x‖ := fun x ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h]
  have hb : ∃ C, ∀ x, ‖(J' ∘ₗ (e : M →ₗ[ℂ] M')) x‖ ≤ C * ‖J x‖ :=
    ⟨1, fun x ↦ by rw [one_mul]; exact (hn x).le⟩
  set F : 𝓗 →L[ℂ] 𝓗' := (J' ∘ₗ (e : M →ₗ[ℂ] M')).extendOfNorm J with hF
  have hFJ : ∀ x, F (J x) = J' (e x) := fun x ↦ LinearMap.extendOfNorm_eq hJ hb x
  have hFn : ∀ y, ‖F y‖ = ‖y‖ := fun y ↦ hJ.induction_on (p := fun y ↦ ‖F y‖ = ‖y‖) y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ by rw [hFJ, hn]
  let W₀ : 𝓗 →ₗᵢ[ℂ] 𝓗' := ⟨F.toLinearMap, hFn⟩
  have hs : Function.Surjective W₀ := by
    have hc : IsClosed (Set.range W₀) := W₀.isometry.isClosedEmbedding.isClosed_range
    refine Set.range_eq_univ.1 (hc.closure_eq ▸ Set.eq_univ_of_univ_subset ?_)
    rw [← hJ'.closure_range]
    refine closure_mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨J (e.symm y), (hFJ _).trans (by rw [e.apply_symm_apply])⟩
  exact ⟨LinearIsometryEquiv.ofSurjective W₀ hs, hFJ⟩

omit [CompleteSpace 𝓗] [CompleteSpace 𝓗'] in
/-- **Unitary equivalence of the self-adjoint operators**: the unitary map carries the closure of
`T` into the closure of `T'`. -/
theorem IsCompactResolvent.mem_graph_closure_map_iff {J : M →ₗ[ℂ] 𝓗} {J' : M' →ₗ[ℂ] 𝓗'} {s : ℝ}
    {R : 𝓗 →L[ℂ] 𝓗} (h : IsCompactResolvent J T s R) {W : 𝓗 ≃ₗᵢ[ℂ] 𝓗'}
    (hW : ∀ x, W (J x) = J' (e x)) (he : ∀ x, T' (e x) = e (T x)) (x y : 𝓗) :
    (W x, W y) ∈ (operatorOn J' T').closure.graph ↔ (x, y) ∈ (operatorOn J T).closure.graph := by
  rw [(h.congr e W (fun x ↦ (hW x).symm) he).mem_graph_closure_iff, h.mem_graph_closure_iff]
  change W (R (W.symm _)) = _ ↔ _
  rw [← map_smul, ← map_add, W.symm_apply_apply, W.injective.eq_iff]

/-- **Unitary equivalence on a preserved space of states.** Let `e : M ≃ M'` intertwine `T` and
`T'`, let `L` be preserved by `T`, and let `J` and `J'` be dense embeddings of `L` and of its image
`e L` with the same inner products. If `T'` has a compact resolvent on `e L`, a unitary map extends
`e` and carries the closure of `T` on `L` into the closure of `T'` on `e L`. -/
theorem exists_unitary_closure {L : Submodule ℂ M} (he : ∀ x, T' (e x) = e (T x))
    (hL : ∀ x ∈ L, T x ∈ L) (hL' : ∀ x ∈ L.map (e : M →ₗ[ℂ] M'), T' x ∈ L.map (e : M →ₗ[ℂ] M'))
    {J : L →ₗ[ℂ] 𝓗} {J' : L.map (e : M →ₗ[ℂ] M') →ₗ[ℂ] 𝓗'} (hJ : DenseRange J)
    (hJ' : DenseRange J')
    (h : ∀ x y : L, ⟪J' ⟨e x, Submodule.mem_map_of_mem x.property⟩,
      J' ⟨e y, Submodule.mem_map_of_mem y.property⟩⟫_ℂ = ⟪J x, J y⟫_ℂ)
    {s : ℝ} {R : 𝓗' →L[ℂ] 𝓗'} (hR : IsCompactResolvent J' (T'.restrict hL') s R) :
    ∃ W : 𝓗 ≃ₗᵢ[ℂ] 𝓗',
      (∀ x : L, W (J x) = J' ⟨e x, Submodule.mem_map_of_mem x.property⟩) ∧
      ∀ u v, (W u, W v) ∈ (operatorOn J' (T'.restrict hL')).closure.graph ↔
        (u, v) ∈ (operatorOn J (T.restrict hL)).closure.graph := by
  let e' : L ≃ₗ[ℂ] L.map (e : M →ₗ[ℂ] M') := e.submoduleMap L
  obtain ⟨W, hW⟩ := exists_unitary_of_inner hJ hJ' e' h
  refine ⟨W, hW, fun u v ↦ ?_⟩
  have key := hR.mem_graph_closure_map_iff (e := e'.symm) (W := W.symm) (J' := J)
    (T' := T.restrict hL)
    (fun x ↦ by rw [LinearIsometryEquiv.symm_apply_eq, hW, e'.apply_symm_apply])
    (fun x ↦ by
      obtain ⟨x, rfl⟩ := e'.surjective x
      rw [e'.symm_apply_apply, LinearEquiv.eq_symm_apply]
      exact Subtype.ext (he (x : M)).symm) (W u) (W v)
  rw [W.symm_apply_apply, W.symm_apply_apply] at key
  exact key.symm

end ManyBody

end

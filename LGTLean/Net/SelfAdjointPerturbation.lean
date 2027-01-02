/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoundedPerturbation
import LGTLean.Net.StoneTheorem

/-!
# Bounded perturbations of essentially self-adjoint operators

Let `J : M → 𝓗` be a linear map with dense range from a complex vector space to a Hilbert space, and
`T`, `B` symmetric operators on `M`.

* If the closure of `T` is self-adjoint and `B` is bounded in the norm of `𝓗`, the closure of
  `T + B` is self-adjoint (`ManyBody.isSelfAdjoint_closure_operatorOn_add`). This is the
  Kato–Rellich theorem `ManyBody.isSelfAdjoint_addOn` with relative bound zero, together with the
  fact that `M` is a core for the sum.
* If every vector of `M` lies in a finite-dimensional subspace that `T` preserves, the closure of
  `T` is self-adjoint (`ManyBody.isSelfAdjoint_closure_of_locallyFinite`).
* Let `T` be diagonal in an orthonormal algebraic basis, with any real eigenvalues, and let `L` be a
  subspace preserved by `T` and `B`. Then the closure of `T + B` on `L` is self-adjoint
  (`ManyBody.isSelfAdjoint_closure_restrict_add`).

No bound from below is assumed, and the eigenvalues may have any multiplicity and any accumulation
points. If finitely many of them lie below every level, the resolvent is compact, by
`ManyBody.exists_isCompactResolvent_restrict`. For `L = M` and the space `ℓ²` see also
`ManyBody.isSelfAdjoint_closure_diagonal_add`.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {𝓗 M : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [AddCommGroup M] [Module ℂ M]
  {J : M →ₗ[ℂ] 𝓗} {T B : Module.End ℂ M}

/-- An operator on `M` and its restriction to the improper subspace `⊤` define the same operator. -/
theorem operatorOn_domRestrict_top (hT : ∀ x ∈ (⊤ : Submodule ℂ M), T x ∈ (⊤ : Submodule ℂ M)) :
    operatorOn (J.domRestrict ⊤) (T.restrict hT) = operatorOn J T := by
  refine congrArg Submodule.toLinearPMap (Submodule.ext fun p ↦ ⟨?_, ?_⟩)
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩

/-- The closure of `T` extends `T`, if `J` is injective. For a dense range and a symmetric `T` see
`ManyBody.mem_graph_closure_operatorOn`. -/
theorem mem_graph_closure_operatorOn_of_injective (hJ : Function.Injective J) (x : M) :
    (J x, J (T x)) ∈ (operatorOn J T).closure.graph := by
  have h1 : (operatorOn J T).graph = LinearMap.range (J.prod (J ∘ₗ T)) :=
    Submodule.toLinearPMap_graph_eq _ (by
      rintro _ ⟨y, rfl⟩ hy
      have h2 : y = 0 := hJ ((show J y = 0 from hy).trans (map_zero _).symm)
      change J (T y) = 0
      rw [h2, map_zero, map_zero])
  exact LinearPMap.le_graph_of_le (LinearPMap.le_closure _) (h1 ▸ ⟨x, rfl⟩)

variable [CompleteSpace 𝓗]

/-- An operator with a self-adjoint closure is symmetric, if `J` is injective. -/
theorem inner_symm_operatorOn_of_isSelfAdjoint (hJ : Function.Injective J)
    (h : IsSelfAdjoint (operatorOn J T).closure) (x y : M) :
    ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ :=
  h.mem_graph_iff_inner.1 (mem_graph_closure_operatorOn_of_injective hJ y) _ _
    (mem_graph_closure_operatorOn_of_injective hJ x)

/-- **A bounded symmetric perturbation of an essentially self-adjoint operator is essentially
self-adjoint**, on the same domain `M`. -/
theorem isSelfAdjoint_closure_operatorOn_add (hJ : DenseRange J)
    (hT : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ)
    (h : IsSelfAdjoint (operatorOn J T).closure)
    (hB : ∀ x y, ⟪J (B x), J y⟫_ℂ = ⟪J x, J (B y)⟫_ℂ) {C : ℝ}
    (hC : ∀ x, ‖J (B x)‖ ≤ C * ‖J x‖) : IsSelfAdjoint (operatorOn J (T + B)).closure := by
  let A : 𝓗 →L[ℂ] 𝓗 := (J ∘ₗ B).extendOfNorm J
  have hA : ∀ x, A (J x) = J (B x) := LinearMap.extendOfNorm_eq hJ ⟨C, hC⟩
  have hAs : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
    hJ.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun x y ↦ by rw [hA, hA, hB]
  -- the self-adjoint operator on the domain of the closure of `T`
  have hK := isSelfAdjoint_addOn h (V := (A : 𝓗 →ₗ[ℂ] 𝓗) ∘ₗ (operatorOn J T).closure.domain.subtype)
    (fun x y ↦ hAs x y) (a := ‖A‖) (b := 0) one_pos fun x ↦ by
      rw [zero_mul, add_zero]
      exact A.le_opNorm x
  have hTB : ∀ x y, ⟪J ((T + B) x), J y⟫_ℂ = ⟪J x, J ((T + B) y)⟫_ℂ := fun x y ↦ by
    simp only [LinearMap.add_apply, map_add, inner_add_left, inner_add_right, hT, hB]
  refine (LinearPMap.eq_of_eq_graph (le_antisymm (fun p hp ↦ ?_) fun p hp ↦ ?_) :
    _ = (operatorOn J (T + B)).closure) ▸ hK
  · obtain ⟨x, y⟩ := p
    obtain ⟨hx, rfl⟩ := mem_graph_addOn.1 hp
    exact forall_mem_graph_closure_operatorOn hJ hT
      (S := {p | (p.1, p.2 + A p.1) ∈ (operatorOn J (T + B)).closure.graph})
      ((isClosable_operatorOn hJ hTB).closure_isClosed.preimage (by fun_prop)) (fun x ↦ by
        have h2 := mem_graph_closure_operatorOn hJ hTB x
        rw [LinearMap.add_apply, map_add] at h2
        rwa [Set.mem_ofPred_eq, hA]) (LinearPMap.mem_graph _ ⟨x, hx⟩)
  · refine forall_mem_graph_closure_operatorOn hJ hTB hK.isClosed (fun x ↦ ?_) hp
    obtain ⟨⟨_, hz⟩, rfl, hz'⟩ := (LinearPMap.mem_graph_iff _).1
      (mem_graph_closure_operatorOn hJ hT x)
    refine mem_graph_addOn.2 ⟨hz, ?_⟩
    rw [LinearMap.add_apply, map_add, ← hA]
    exact congrArg (· + A (J x)) hz'

/-- **A symmetric operator on a dense range is essentially self-adjoint if every vector lies in a
finite-dimensional subspace that it preserves.** -/
theorem isSelfAdjoint_closure_of_locallyFinite (hJ : DenseRange J)
    (hT : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ)
    (h : ∀ x, ∃ N : Submodule ℂ M, FiniteDimensional ℂ N ∧ x ∈ N ∧ ∀ y ∈ N, T y ∈ N) :
    IsSelfAdjoint (operatorOn J T).closure := by
  refine isSelfAdjoint_closure_operatorOn hJ hT fun μ hμ ψ hψ ↦
    hJ.eq_zero_of_inner_right ℂ fun x ↦ ?_
  obtain ⟨N, _, hx, hN⟩ := h x
  -- the projection `J z` of `ψ` to `J N` is orthogonal to `J (T + i μ) z`
  obtain ⟨z, hz, hzψ⟩ := (N.map J).starProjection_apply_mem ψ
  have h1 : ∀ y ∈ N, ⟪J y, ψ⟫_ℂ = ⟪J y, J z⟫_ℂ := fun y hy ↦ by
    rw [hzψ, ← sub_eq_zero, ← inner_sub_right]
    exact (Submodule.mem_orthogonal _ _).1 ((N.map J).sub_starProjection_mem_orthogonal ψ) _
      ⟨y, hy, rfl⟩
  have h2 : ⟪J (T z) + (μ * Complex.I) • J z, J z⟫_ℂ = 0 := by
    have h3 := hψ z
    rw [← map_smul, ← map_add] at h3 ⊢
    rwa [h1 _ (N.add_mem (hN z hz) (N.smul_mem _ hz))] at h3
  have h3 : J z = 0 := by
    have h4 : (⟪J (T z), J z⟫_ℂ).im = 0 := by
      have h5 := congrArg Complex.im (hT z z)
      rw [← inner_conj_symm (J z), Complex.conj_im] at h5
      linarith
    have h5 := congrArg Complex.im h2
    rw [inner_add_left, inner_smul_left, inner_self_eq_norm_sq_to_K] at h5
    have h6 : μ * ‖J z‖ ^ 2 = 0 := by
      simpa [h4, ← Complex.ofReal_pow] using h5
    have h7 := (mul_eq_zero.1 h6).resolve_left (abs_ne_zero.1 (hμ ▸ one_ne_zero))
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h7)
  rw [h1 x hx, h3, inner_zero_right]

variable {κ : Type*} {b : Module.Basis κ ℂ M} {L : Submodule ℂ M}

/-- **A diagonal operator plus a bounded symmetric one is essentially self-adjoint on every subspace
`L` that both preserve**, in every Hilbert space in which `L` is isometrically and densely embedded.
The eigenvalues are real and otherwise arbitrary. -/
theorem isSelfAdjoint_closure_restrict_add {J : L →ₗ[ℂ] 𝓗} (hJ : DenseRange J)
    (hb : ∀ x y : L, ⟪J x, J y⟫_ℂ = basisInner b (x : M) y) {ev : κ → ℝ}
    (hT : ∀ k, T (b k) = (ev k : ℂ) • b k) (hTL : ∀ x ∈ L, T x ∈ L) (hBL : ∀ x ∈ L, B x ∈ L)
    (hB : ∀ x y : L, ⟪J ⟨B x, hBL x x.property⟩, J y⟫_ℂ = ⟪J x, J ⟨B y, hBL y y.property⟩⟫_ℂ)
    {C : ℝ} (hC : ∀ x : L, ‖J ⟨B x, hBL x x.property⟩‖ ≤ C * ‖J x‖) :
    IsSelfAdjoint (operatorOn J
      ((T + B).restrict fun x hx ↦ L.add_mem (hTL x hx) (hBL x hx))).closure := by
  have hTs : ∀ x y : L, ⟪J (T.restrict hTL x), J y⟫_ℂ = ⟪J x, J (T.restrict hTL y)⟫_ℂ :=
    fun x y ↦ by
      rw [hb, hb]
      exact isAdjoint_of_eigenbasis b hT x y
  have hTB : ((T + B).restrict fun x hx ↦ L.add_mem (hTL x hx) (hBL x hx)) =
      T.restrict hTL + B.restrict hBL := rfl
  rw [hTB]
  refine isSelfAdjoint_closure_operatorOn_add hJ hTs
    (isSelfAdjoint_closure_of_locallyFinite hJ hTs fun x ↦ ?_) (B := B.restrict hBL) hB hC
  -- the span of the basis vectors in the support of `x`, intersected with `L`
  let S := Submodule.span ℂ (b '' (b.repr (x : M)).support)
  have hS : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ ((b.repr (x : M)).support.finite_toSet.image b)
  refine ⟨S.comap L.subtype, ?_, b.mem_span_image.2 subset_rfl, fun y hy ↦ ?_⟩
  · exact Module.Finite.of_injective ((L.subtype.domRestrict (S.comap L.subtype)).codRestrict S
      fun x ↦ x.property) fun x y hxy ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : S ↦ (z : M)) hxy))
  · refine (Submodule.span_le (p := S.comap T)).2 ?_ hy
    rintro _ ⟨k, hk, rfl⟩
    change T (b k) ∈ S
    rw [hT]
    exact S.smul_mem _ (Submodule.subset_span ⟨k, hk, rfl⟩)

end ManyBody

end

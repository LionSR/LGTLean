/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Essentially self-adjoint operators with compact resolvent

Let `J : M → 𝓗` be a linear map with dense range from a complex vector space to a Hilbert space and
`T` an operator on `M`. It defines the unbounded operator `J x ↦ J T x` on the range of `J`
(`ManyBody.operatorOn`). A *compact resolvent* of `T` at `-s` (`ManyBody.IsCompactResolvent`) is a
compact, symmetric, nonnegative bounded operator `R` with `R (J T x + s J x) = J x` for all `x`,
where the vectors `J T x + s J x` are dense. When it exists,

* the closure `H` of the operator `J x ↦ J T x` is self-adjoint
  (`ManyBody.IsCompactResolvent.isSelfAdjoint_closure`), and `R` is the inverse of `H + s`
  (`ManyBody.IsCompactResolvent.mem_graph_closure_iff`);
* the Hilbert space has an orthonormal basis of eigenvectors of `H`, with real eigenvalues of which
  finitely many lie below every level (`ManyBody.IsCompactResolvent.exists_hilbertBasis_resolvent`);
* the spectrum of `H` is the set of the eigenvalues
  (`ManyBody.IsCompactResolvent.mem_spectrumSet_iff`).

The bounded operator `R` carries the whole argument: Mathlib has the spectral theorem for compact
self-adjoint operators and the Fredholm alternative, and no spectral theory of unbounded operators.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

universe u

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- **The spectrum of a closed operator** `A` with domain in a Hilbert space: the numbers `z` for
which `A - z` is not a bijection from the domain of `A` onto the space. For a closed operator the
inverse of a bijective `A - z` is bounded, by the closed graph theorem. -/
def spectrumSet (A : 𝓗 →ₗ.[ℂ] 𝓗) : Set ℂ :=
  {z | ¬ Function.Bijective fun x : A.domain ↦ A x - z • (x : 𝓗)}

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The operator `J x ↦ J T x` on the range of `J`**, for `J T x` depending only on `J x`. -/
def operatorOn (J : M →ₗ[ℂ] 𝓗) (T : Module.End ℂ M) : 𝓗 →ₗ.[ℂ] 𝓗 :=
  (LinearMap.range (J.prod (J ∘ₗ T))).toLinearPMap

/-- **A compact resolvent** `R = (T + s)⁻¹` of an operator `T` on a space `M` that a linear map `J`
sends to a dense subspace of a Hilbert space. -/
structure IsCompactResolvent (J : M →ₗ[ℂ] 𝓗) (T : Module.End ℂ M) (s : ℝ) (R : 𝓗 →L[ℂ] 𝓗) :
    Prop where
  isCompactOperator : IsCompactOperator R
  isSymmetric : (R : 𝓗 →ₗ[ℂ] 𝓗).IsSymmetric
  re_inner_nonneg : ∀ y, 0 ≤ (⟪y, R y⟫_ℂ).re
  apply_add : ∀ x, R (J (T x) + (s : ℂ) • J x) = J x
  denseRange_embedding : DenseRange J
  denseRange_add : DenseRange fun x ↦ J (T x) + (s : ℂ) • J x

namespace IsCompactResolvent

variable {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M} {s : ℝ} {R : 𝓗 →L[ℂ] 𝓗}
  (h : IsCompactResolvent J T s R)

include h

theorem inner_apply (x y : 𝓗) : ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ :=
  h.isSymmetric x y

/-- A resolvent is injective. -/
theorem eq_zero_of_apply_eq_zero {y : 𝓗} (hy : R y = 0) : y = 0 := by
  refine h.denseRange_embedding.eq_zero_of_inner_left ℂ fun x ↦ ?_
  rw [← h.apply_add x, ← h.inner_apply, hy, inner_zero_left]

theorem graph_operatorOn :
    (operatorOn J T).graph = LinearMap.range (J.prod (J ∘ₗ T)) := by
  refine Submodule.toLinearPMap_graph_eq _ ?_
  rintro _ ⟨x, rfl⟩ hx
  change J x = 0 at hx
  change J (T x) = 0
  have h1 := h.apply_add x
  rw [hx, smul_zero, add_zero] at h1
  exact h.eq_zero_of_apply_eq_zero h1

theorem closure_graph :
    ((operatorOn J T).graph.topologicalClosure : Set (𝓗 × 𝓗)) =
      {p | R (p.2 + (s : ℂ) • p.1) = p.1} := by
  rw [h.graph_operatorOn, Submodule.topologicalClosure_coe]
  refine Set.Subset.antisymm (closure_minimal ?_ ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact h.apply_add x
  · exact isClosed_eq (R.continuous.comp (continuous_snd.add (continuous_fst.const_smul _)))
      continuous_fst
  · rintro ⟨x, y⟩ hxy
    let φ : 𝓗 → 𝓗 × 𝓗 := fun z ↦ (R z, z - (s : ℂ) • R z)
    have hφ : Continuous φ :=
      R.continuous.prodMk (continuous_id.sub (R.continuous.const_smul _))
    have h1 : φ (y + (s : ℂ) • x) = (x, y) := by
      change R (y + (s : ℂ) • x) = x at hxy
      simp only [φ, hxy, add_sub_cancel_right]
    rw [← h1]
    refine map_mem_closure hφ (h.denseRange_add _) ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    simp only [φ, h.apply_add, add_sub_cancel_right]
    rfl

theorem isClosable : (operatorOn J T).IsClosable := by
  refine ⟨(operatorOn J T).graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq _ ?_).symm⟩
  rintro ⟨x, y⟩ hx (h0 : x = 0)
  have h1 : (x, y) ∈ {p : 𝓗 × 𝓗 | R (p.2 + (s : ℂ) • p.1) = p.1} := h.closure_graph ▸ hx
  change R (y + (s : ℂ) • x) = x at h1
  rw [h0, smul_zero, add_zero] at h1
  exact h.eq_zero_of_apply_eq_zero h1

/-- **`R` is the inverse of `H + s`**, for the closure `H` of the operator: `x` is in the domain of
`H` with `H x = y` exactly when `R (y + s x) = x`. -/
theorem mem_graph_closure_iff {x y : 𝓗} :
    (x, y) ∈ (operatorOn J T).closure.graph ↔ R (y + (s : ℂ) • x) = x := by
  rw [← h.isClosable.graph_closure_eq_closure_graph, ← SetLike.mem_coe, h.closure_graph]
  rfl

theorem apply_mem_graph (z : 𝓗) :
    (R z, z - (s : ℂ) • R z) ∈ (operatorOn J T).closure.graph := by
  rw [h.mem_graph_closure_iff, sub_add_cancel]

/-- The closure extends the operator on the range of `J`. -/
theorem embedding_mem_graph (x : M) : (J x, J (T x)) ∈ (operatorOn J T).closure.graph :=
  h.mem_graph_closure_iff.2 (h.apply_add x)

theorem dense_domain_closure : Dense ((operatorOn J T).closure.domain : Set 𝓗) := by
  refine h.denseRange_embedding.mono ?_
  rintro _ ⟨x, rfl⟩
  exact LinearPMap.mem_domain_of_mem_graph (h.embedding_mem_graph x)

/-- **The closure of an operator with a compact resolvent is self-adjoint.** -/
theorem isSelfAdjoint_closure [CompleteSpace 𝓗] : IsSelfAdjoint (operatorOn J T).closure := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine LinearPMap.eq_of_eq_graph ?_
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint h.dense_domain_closure]
  ext ⟨x, y⟩
  have key : ∀ z, ⟪z - (s : ℂ) • R z, x⟫_ℂ - ⟪R z, y⟫_ℂ =
      ⟪z, x - R (y + (s : ℂ) • x)⟫_ℂ := fun z ↦ by
    rw [inner_sub_left, inner_smul_left, h.inner_apply, h.inner_apply, map_add, map_smul,
      inner_sub_right, inner_add_right, inner_smul_right, Complex.conj_ofReal]
    ring
  rw [Submodule.mem_adjoint_iff, h.mem_graph_closure_iff]
  constructor
  · intro h1
    have h2 : x - R (y + (s : ℂ) • x) = 0 := by
      refine ext_inner_left ℂ fun z ↦ ?_
      rw [← key, inner_zero_right]
      exact h1 _ _ (h.apply_mem_graph z)
    exact (sub_eq_zero.1 h2).symm
  · intro h1 a b hab
    have h2 := h.mem_graph_closure_iff.1 hab
    have h3 := key (b + (s : ℂ) • a)
    rwa [h2, h1, sub_self, inner_zero_right, add_sub_cancel_right] at h3

/-- The closure is symmetric. -/
theorem inner_symm_of_mem_graph {x x' y y' : 𝓗} (hx : (x, x') ∈ (operatorOn J T).closure.graph)
    (hy : (y, y') ∈ (operatorOn J T).closure.graph) : ⟪x', y⟫_ℂ = ⟪x, y'⟫_ℂ := by
  have h1 := h.inner_apply (x' + (s : ℂ) • x) (y' + (s : ℂ) • y)
  rw [h.mem_graph_closure_iff.1 hx, h.mem_graph_closure_iff.1 hy, inner_add_right, inner_add_left,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal] at h1
  exact (add_right_cancel h1).symm

/-! ### The eigenbasis -/

/-- An eigenvector of `R` with the eigenvalue `r ≠ 0` is one of `H` with the eigenvalue
`1/r - s`. -/
theorem mem_graph_of_apply_eq {v : 𝓗} {r : ℝ} (hr : r ≠ 0) (hv : R v = (r : ℂ) • v) :
    (v, ((r⁻¹ - s : ℝ) : ℂ) • v) ∈ (operatorOn J T).closure.graph := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [h.mem_graph_closure_iff, ← add_smul, map_smul, hv, smul_smul]
  push_cast
  rw [sub_add_cancel, inv_mul_cancel₀ hr', one_smul]

omit h in
/-- **The spectral theorem for a compact, symmetric, nonnegative and injective operator**: an
orthonormal basis of eigenvectors with positive eigenvalues, finitely many of them above every
positive level. -/
theorem _root_.ManyBody.exists_hilbertBasis_of_isCompactOperator [CompleteSpace 𝓗]
    {R : 𝓗 →L[ℂ] 𝓗} (hc : IsCompactOperator R) (hs : (R : 𝓗 →ₗ[ℂ] 𝓗).IsSymmetric)
    (hn : ∀ y, 0 ≤ (⟪y, R y⟫_ℂ).re) (hi : ∀ y, R y = 0 → y = 0) :
    ∃ (η : Type u) (v : HilbertBasis η ℂ 𝓗) (r : η → ℝ), (∀ j, 0 < r j) ∧
      (∀ j, R (v j) = (r j : ℂ) • v j) ∧ ∀ ε, 0 < ε → {j | ε ≤ r j}.Finite := by
  classical
  let F : ℂ → Submodule ℂ 𝓗 := Module.End.eigenspace (R : 𝓗 →ₗ[ℂ] 𝓗)
  have hF : ∀ μ, CompleteSpace (F μ) := fun μ ↦ by
    have : IsClosed (F μ : Set 𝓗) := by
      have h1 : (F μ : Set 𝓗) = {x | R x = μ • x} := by
        ext x
        exact Module.End.mem_eigenspace_iff
      rw [h1]
      exact isClosed_eq R.continuous (continuous_const_smul μ)
    exact this.completeSpace_coe
  choose w b hb using fun μ ↦ exists_hilbertBasis ℂ (F μ)
  let u : (Σ μ, w μ) → 𝓗 := fun k ↦ ((b k.1 k.2 : F k.1) : 𝓗)
  have hu : Orthonormal ℂ u :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      fun μ ↦ (b μ).orthonormal
  have hspan : (Submodule.span ℂ (Set.range u))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    have h1 : x ∈ (⨆ μ, F μ)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro y hy
      have h2 : (⨆ μ, F μ) ≤ (ℂ ∙ x)ᗮ := by
        refine iSup_le fun μ z hz ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
        have h3 := ((b μ).hasSum_repr ⟨z, hz⟩).mapL ((innerSL ℂ x).comp (F μ).subtypeL)
        refine h3.unique ?_
        have h4 : ∀ i, ((innerSL ℂ x).comp (F μ).subtypeL) ((b μ).repr ⟨z, hz⟩ i • b μ i) = 0 :=
          fun i ↦ by
            rw [map_smul]
            have h5 := (Submodule.mem_orthogonal' _ _).1 hx (u ⟨μ, i⟩)
              (Submodule.subset_span ⟨_, rfl⟩)
            change _ • ⟪x, u ⟨μ, i⟩⟫_ℂ = 0
            rw [h5, smul_zero]
        simp only [h4]
        exact hasSum_zero
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h2 hy)
    have h2 := R.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs
    exact (Submodule.mem_bot ℂ).1 (h2 ▸ h1)
  let v := HilbertBasis.mkOfOrthogonalEqBot hu hspan
  have hv : ∀ k, v k = u k := fun k ↦ by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hev : ∀ k : Σ μ, w μ, R (u k) = k.1 • u k := fun k ↦
    Module.End.mem_eigenspace_iff.1 (b k.1 k.2).property
  have hre : ∀ k : Σ μ, w μ, ((k.1.re : ℝ) : ℂ) = k.1 := fun k ↦ Complex.conj_eq_iff_re.1
    (hs.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hev k), hu.ne_zero k⟩))
  have hev' : ∀ k, R (v k) = ((k.1.re : ℝ) : ℂ) • v k := fun k ↦ by rw [hv, hre, hev]
  have hpos : ∀ k : Σ μ, w μ, 0 < k.1.re := fun k ↦ by
    have h1 := hn (v k)
    rw [hev', inner_smul_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 k] at h1
    refine lt_of_le_of_ne (by simpa using h1) fun h0 ↦ v.orthonormal.ne_zero k ?_
    refine hi _ ?_
    rw [hev', ← h0, Complex.ofReal_zero, zero_smul]
  refine ⟨Σ μ, w μ, v, fun k ↦ k.1.re, hpos, hev', fun ε hε ↦ ?_⟩
  -- infinitely many eigenvectors with eigenvalues at least `ε` have separated images
  by_contra hinf
  let f := Set.Infinite.natEmbedding {j : Σ μ, w μ | ε ≤ j.1.re} hinf
  obtain ⟨K, hK, hK'⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨y, -, ψ, hψ, hy⟩ := hK.tendsto_subseq (x := fun n ↦ R (v (f n)))
    fun n ↦ hK' ⟨v (f n), by simp [v.orthonormal.1], rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hy.cauchySeq ε hε
  have h1 := hN (N + 1) N.le_succ
  set i := (f (ψ (N + 1)) : Σ μ, w μ)
  set j := (f (ψ N) : Σ μ, w μ)
  have hij : i ≠ j := fun hij ↦
    absurd (hψ.injective (f.injective (Subtype.ext hij))) N.succ_ne_self
  have h2 : ⟪v i, R (v i) - R (v j)⟫_ℂ = ((i.1.re : ℝ) : ℂ) := by
    rw [hev', hev', inner_sub_right, inner_smul_right, inner_smul_right,
      v.orthonormal.2 hij, inner_self_eq_norm_sq_to_K, v.orthonormal.1 i]
    simp
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (v i) (R (v i) - R (v j))
  rw [h2, v.orthonormal.1 i, one_mul, Complex.norm_real, ← dist_eq_norm] at h3
  have h4 : ε ≤ i.1.re := (f (ψ (N + 1))).property
  exact absurd (h4.trans ((le_abs_self _).trans h3)) (not_le.2 h1)

/-- **The spectral theorem for an operator with compact resolvent**: an orthonormal basis of
eigenvectors of the closure with real eigenvalues, finitely many of them below every level. The
eigenvalues are the numbers `1/r - s`, with `r > 0` those of `R`. -/
theorem exists_hilbertBasis_resolvent [CompleteSpace 𝓗] :
    ∃ (η : Type u) (v : HilbertBasis η ℂ 𝓗) (r : η → ℝ), (∀ j, 0 < r j) ∧
      (∀ j, R (v j) = (r j : ℂ) • v j) ∧ ∀ ε, 0 < ε → {j | ε ≤ r j}.Finite :=
  exists_hilbertBasis_of_isCompactOperator h.isCompactOperator h.isSymmetric h.re_inner_nonneg
    fun _ ↦ h.eq_zero_of_apply_eq_zero

/-! ### The spectrum -/

/-- **The spectrum of an operator with compact resolvent consists of its eigenvalues.** -/
theorem mem_spectrumSet_iff [CompleteSpace 𝓗] (z : ℂ) :
    z ∈ spectrumSet (operatorOn J T).closure ↔
      ∃ x ≠ 0, (x, z • x) ∈ (operatorOn J T).closure.graph := by
  set A := (operatorOn J T).closure with hA
  have hgr : ∀ x : A.domain, ((x : 𝓗), A x) ∈ A.graph := fun x ↦ A.mem_graph x
  constructor
  · intro hz
    by_contra! hne
    refine hz ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · by_contra hxy'
      refine hne ((x : 𝓗) - y) (fun h0 ↦ hxy' (Subtype.ext (sub_eq_zero.1 h0))) ?_
      have h1 := A.graph.sub_mem (hgr x) (hgr y)
      have h2 : A x - A y = z • ((x : 𝓗) - y) := by
        simp only at hxy
        rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, hxy]
      rwa [Prod.mk_sub_mk, h2] at h1
    · -- `x = R u` with `u - (s + z) R u = y`
      have hsurj : Function.Surjective fun u ↦ u - ((s : ℂ) + z) • R u := by
        by_cases h0 : (s : ℂ) + z = 0
        · exact fun u ↦ ⟨u, by simp [h0]⟩
        rcases h.isCompactOperator.hasEigenvalue_or_mem_resolventSet (inv_ne_zero h0) with h1 | h1
        · obtain ⟨u, hu, hu0⟩ := h1.exists_hasEigenvector
          have hu' : R u = ((s : ℂ) + z)⁻¹ • u := Module.End.mem_eigenspace_iff.1 hu
          refine absurd (h.mem_graph_closure_iff.2 ?_) (hne u hu0)
          rw [← add_smul, map_smul, hu', smul_smul, add_comm z, mul_inv_cancel₀ h0, one_smul]
        · rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at h1
          intro u
          obtain ⟨u', hu'⟩ := h1.2 (((s : ℂ) + z)⁻¹ • u)
          refine ⟨u', ?_⟩
          have h2 : ((s : ℂ) + z)⁻¹ • u' - R u' = ((s : ℂ) + z)⁻¹ • u := hu'
          have h3 := congrArg (((s : ℂ) + z) • ·) h2
          simpa only [smul_sub, smul_smul, mul_inv_cancel₀ h0, one_smul] using h3
      obtain ⟨u, hu⟩ := hsurj y
      obtain ⟨x, hx, hx'⟩ := (LinearPMap.mem_graph_iff _).1 (h.apply_mem_graph u)
      refine ⟨x, ?_⟩
      change A x - z • (x : 𝓗) = y
      rw [hx', hx, ← hu]
      module
  · rintro ⟨x, hx0, hx⟩ hbij
    obtain ⟨x', hx', hx''⟩ := (LinearPMap.mem_graph_iff _).1 hx
    change (x' : 𝓗) = x at hx'
    change A x' = z • x at hx''
    have h1 : x' = 0 := hbij.1 (by
      change A x' - z • (x' : 𝓗) = A 0 - z • ((0 : A.domain) : 𝓗)
      rw [hx'', hx', sub_self, LinearPMap.map_zero, Submodule.coe_zero, smul_zero, sub_self])
    exact hx0 (by rw [← hx', h1, Submodule.coe_zero])

end IsCompactResolvent

end ManyBody

end

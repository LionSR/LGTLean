/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.Order

/-!
# Orthonormal eigenbases of locally finite symmetric operators

A complex inner product space of countable algebraic dimension, not complete, has an algebraic basis
that is orthonormal, by the Gram–Schmidt process. If a symmetric operator `T` on it is locally
finite, every vector lying in a finite-dimensional invariant subspace, the space is the algebraic
direct sum of the eigenspaces of `T` and the orthonormal basis can be chosen to consist of
eigenvectors (`ManyBody.exists_orthonormal_eigenbasis`). An example is the Casimir operator on the
representative functions of a compact matrix group with the inner product of `L²`.

This file mentions no gauge theory and belongs in QICLean, with `LGTLean/Net/BasisInner.lean`.

## Main results

* `ManyBody.exists_orthonormal_basis` — the Gram–Schmidt basis.
* `ManyBody.iSup_eigenspace_eq_top` — a locally finite symmetric operator is diagonalizable.
* `ManyBody.exists_orthonormal_eigenbasis`.
* `ManyBody.eq_basisInner` — a sesquilinear form for which `b` is orthonormal is
  `ManyBody.basisInner b`.
* `ManyBody.basisInner_apply_of_eigenbasis` — `⟨u, T u⟩ = Σ_k λ_k |u_k|²`.
-/

open Module

namespace ManyBody

variable {M : Type*}

/-- A sesquilinear form for which the basis `b` is orthonormal is the inner product
`ManyBody.basisInner b`. -/
theorem eq_basisInner {κ : Type*} [DecidableEq κ] [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis κ ℂ M) {B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) : B = basisInner b :=
  b.ext fun i ↦ b.ext fun j ↦ by rw [hB, basisInner_basis]

/-- The coefficients of `T u` in a basis of eigenvectors of `T`. -/
theorem repr_apply_of_eigenbasis {κ : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis κ ℂ M) {T : Module.End ℂ M} {ev : κ → ℝ}
    (hT : ∀ k, T (b k) = (ev k : ℂ) • b k) (u : M) (k : κ) :
    b.repr (T u) k = ev k * b.repr u k := by
  classical
  have h : Finsupp.lapply k ∘ₗ b.repr.toLinearMap ∘ₗ T =
      (ev k : ℂ) • (Finsupp.lapply k ∘ₗ b.repr.toLinearMap : M →ₗ[ℂ] ℂ) := by
    refine b.ext fun j ↦ ?_
    change b.repr (T (b j)) k = (ev k : ℂ) * b.repr (b j) k
    rw [hT, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
    by_cases hj : j = k
    · rw [hj]
    · rw [Finsupp.single_eq_of_ne' hj, mul_zero, mul_zero]
  exact LinearMap.congr_fun h u

/-- **The quadratic form of an operator in an eigenbasis**: `⟨u, T u⟩ = Σ_k λ_k |u_k|²`. -/
theorem basisInner_apply_of_eigenbasis {κ : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis κ ℂ M) {T : Module.End ℂ M} {ev : κ → ℝ}
    (hT : ∀ k, T (b k) = (ev k : ℂ) • b k) (u : M) :
    basisInner b u (T u) = ((∑ k ∈ (b.repr u).support, ev k * ‖b.repr u k‖ ^ 2 : ℝ) : ℂ) := by
  rw [basisInner_eq_sum b subset_rfl]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [repr_apply_of_eigenbasis b hT, ← Complex.conj_mul', starRingEnd_apply]
  ring

/-- The square of the norm of `u` is the sum of the `|u_k|²`. -/
theorem basisInner_self_eq_sum {κ : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis κ ℂ M) (u : M) :
    basisInner b u u = ((∑ k ∈ (b.repr u).support, ‖b.repr u k‖ ^ 2 : ℝ) : ℂ) := by
  have h := basisInner_apply_of_eigenbasis b (T := 1) (ev := 1) (by simp) u
  simpa using h

variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- **An inner product space of countable dimension has an orthonormal algebraic basis.** -/
theorem exists_orthonormal_basis (h : Module.rank ℂ M ≤ Cardinal.aleph0) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ M), Orthonormal ℂ b := by
  classical
  let c := Module.Basis.ofVectorSpace ℂ M
  have hc : Countable (Module.Basis.ofVectorSpaceIndex ℂ M) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact c.mk_eq_rank''.trans_le h
  obtain ⟨φ, hφ⟩ := exists_injective_nat (Module.Basis.ofVectorSpaceIndex ℂ M)
  let c' : Module.Basis (Set.range φ) ℂ M := c.reindex (Equiv.ofInjective φ hφ)
  let _ : DecidablePred (· ∈ Set.range φ) := Classical.decPred _
  let _ : LocallyFiniteOrderBot (Set.range φ) :=
    inferInstanceAs (LocallyFiniteOrderBot {x // x ∈ Set.range φ})
  have hon := InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℂ) c'.linearIndependent
  have hsp : ⊤ ≤ Submodule.span ℂ
      (Set.range (InnerProductSpace.gramSchmidtNormed ℂ c')) := by
    rw [← Set.image_univ, InnerProductSpace.span_gramSchmidtNormed, Set.image_univ,
      InnerProductSpace.span_gramSchmidt, c'.span_eq]
  exact ⟨Set.range φ, Module.Basis.mk hon.linearIndependent hsp, by simpa using hon⟩

variable {T : Module.End ℂ M}

/-- **A locally finite symmetric operator is diagonalizable.** -/
theorem iSup_eigenspace_eq_top (hT : T.IsSymmetric)
    (hfin : ∀ f, ∃ W : Submodule ℂ M, FiniteDimensional ℂ W ∧ f ∈ W ∧ ∀ g ∈ W, T g ∈ W) :
    ⨆ μ, Module.End.eigenspace T μ = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨W, hW, hf, hTW⟩ := hfin f
  have hsym : (T.restrict hTW).IsSymmetric := hT.restrict_invariant hTW
  have h1 := Submodule.orthogonal_eq_bot_iff.1 hsym.orthogonalComplement_iSup_eigenspaces_eq_bot
  have h2 : (⟨f, hf⟩ : W) ∈ ⨆ μ, Module.End.eigenspace (T.restrict hTW) μ := h1 ▸ Submodule.mem_top
  have h3 := Submodule.mem_map_of_mem (f := W.subtype) h2
  rw [Submodule.map_iSup] at h3
  have h4 : ∀ μ, (Module.End.eigenspace (T.restrict hTW) μ).map W.subtype ≤
      Module.End.eigenspace T μ := fun μ ↦ ?_
  · exact (iSup_mono h4 : _ ≤ ⨆ μ, Module.End.eigenspace T μ) h3
  rintro _ ⟨x, hx, rfl⟩
  exact Module.End.mem_eigenspace_iff.2
    (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx))

/-- **An orthonormal eigenbasis** of a locally finite symmetric operator on an inner product space
of countable dimension, with real eigenvalues. -/
theorem exists_orthonormal_eigenbasis (h : Module.rank ℂ M ≤ Cardinal.aleph0)
    (hT : T.IsSymmetric)
    (hfin : ∀ f, ∃ W : Submodule ℂ M, FiniteDimensional ℂ W ∧ f ∈ W ∧ ∀ g ∈ W, T g ∈ W) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ M) (ev : κ → ℝ), Orthonormal ℂ b ∧
      ∀ k, T (b k) = (ev k : ℂ) • b k := by
  classical
  choose α v hv using fun μ : ℂ ↦ exists_orthonormal_basis
    ((Submodule.rank_le (Module.End.eigenspace T μ)).trans h)
  have hint : DirectSum.IsInternal (Module.End.eigenspace T) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.eigenspaces_iSupIndep
      (iSup_eigenspace_eq_top hT hfin)
  let b := hint.collectedBasis v
  have hb : Orthonormal ℂ b := DirectSum.IsInternal.collectedBasis_orthonormal
    hT.orthogonalFamily_eigenspaces hint hv
  have hev : ∀ k, T (b k) = k.1 • b k := fun k ↦
    Module.End.mem_eigenspace_iff.1 (hint.collectedBasis_mem v k)
  refine ⟨_, b, fun k ↦ k.1.re, hb, fun k ↦ ?_⟩
  have hre : ((k.1.re : ℝ) : ℂ) = k.1 := Complex.conj_eq_iff_re.1
    (hT.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hev k), hb.ne_zero k⟩))
  rw [hre, hev]

end ManyBody

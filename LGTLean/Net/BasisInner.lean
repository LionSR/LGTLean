/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.Module.LinearMap.Star
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The inner product in which a basis is orthonormal

A space of finitely supported wave functions over an infinite basis, such as the representation
basis of a link of a compact group, carries no `InnerProductSpace` instance, but every basis `b`
of a complex vector space `M` defines the inner product in which `b` is orthonormal: the `ℓ²`
pairing `⟨u, v⟩ = Σ_k conj(u_k) v_k` of the coefficients of `u` and `v` in `b`, a finite sum
(`ManyBody.basisInner`). It is conjugate-linear in the first argument and linear in the second,
as in physics and in Mathlib, and positive definite.

An operator that is diagonal in `b` with entries `0` and `1`, `P b_k = b_k` or `0`, such as the
projection onto a sector spanned by basis states, is self-adjoint for this inner product
(`ManyBody.basisInner_map_left`).

This file mentions no gauge theory and belongs in QICLean. It is stated here while its interface
is unsettled, and moves to QICLean together with `ManyBody.LocalNet`.

## Main definitions

* `ManyBody.basisInner` — the inner product `Σ_k conj(u_k) v_k` of the coefficients in a basis.

## Main results

* `ManyBody.basisInner_basis` — the basis is orthonormal.
* `ManyBody.basisInner_self_nonneg`, `ManyBody.basisInner_self_eq_zero_iff` — positive
  definiteness.
* `ManyBody.linearIndependent_of_basisInner_eq_ite` — an orthonormal family is linearly
  independent.
* `ManyBody.basisInner_map_left` — a `0`–`1` diagonal operator is self-adjoint.
* `ManyBody.basisInner_map_of_basis` — a map sending a basis injectively into another, up to
  phases, preserves the inner products.
* `ManyBody.dfinsuppBasis_apply` — the vectors of the basis of a direct sum.
* `ManyBody.basisInner_dfinsuppBasis` — the inner product of a direct sum is the sum of the
  inner products of the summands.
-/

open scoped ComplexOrder Real

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The inner product in which the basis `b` is orthonormal**: `⟨u, v⟩ = Σ_k conj(u_k) v_k` for
the coefficients `u_k`, `v_k` of `u` and `v` in `b`, the `ℓ²` pairing of finitely supported
functions. -/
def basisInner (b : Module.Basis κ ℂ M) : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v ↦ (b.repr u).sum fun k x ↦ star x * b.repr v k)
    (fun u u' v ↦ by
      rw [map_add]
      exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [star_add, add_mul])
    (fun c u v ↦ by
      rw [map_smul, Finsupp.sum_smul_index' fun _ ↦ by simp, smul_eq_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun k _ ↦ ?_
      rw [smul_eq_mul, star_mul', starRingEnd_apply]
      ring)
    (fun u v v' ↦ by
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun k _ ↦ ?_
      simp [mul_add])
    (fun c u v ↦ by
      rw [smul_eq_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun k _ ↦ ?_
      simp only [map_smul, _root_.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring)

theorem basisInner_apply (b : Module.Basis κ ℂ M) (u v : M) :
    basisInner b u v = (b.repr u).sum fun k x ↦ star x * b.repr v k :=
  rfl

/-- The inner product as a sum over any finite set of basis indices containing the coefficients
of `u`. -/
theorem basisInner_eq_sum (b : Module.Basis κ ℂ M) {u : M} {s : Finset κ}
    (hs : (b.repr u).support ⊆ s) (v : M) :
    basisInner b u v = ∑ k ∈ s, star (b.repr u k) * b.repr v k := by
  rw [basisInner_apply]
  exact Finsupp.sum_of_support_subset _ hs _ fun _ _ ↦ by simp

/-- **The basis is orthonormal** for `basisInner b`. -/
theorem basisInner_basis [DecidableEq κ] (b : Module.Basis κ ℂ M) (i j : κ) :
    basisInner b (b i) (b j) = if i = j then 1 else 0 := by
  rw [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp), b.repr_self,
    Finsupp.single_apply]
  simp

/-- The inner product does not depend on the indexing of the basis. -/
theorem basisInner_reindex {κ' : Type*} (b : Module.Basis κ ℂ M) (e : κ ≃ κ') :
    basisInner (b.reindex e) = basisInner b := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [basisInner_apply, basisInner_apply, Module.Basis.repr_reindex, Finsupp.sum_equivMapDomain]
  simp

/-- The inner product is positive semidefinite. -/
theorem basisInner_self_nonneg (b : Module.Basis κ ℂ M) (u : M) : 0 ≤ basisInner b u u := by
  rw [basisInner_apply]
  exact Finset.sum_nonneg fun k _ ↦ star_mul_self_nonneg _

/-- **The inner product is positive definite.** -/
theorem basisInner_self_eq_zero_iff (b : Module.Basis κ ℂ M) {u : M} :
    basisInner b u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [basisInner_apply, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ star_mul_self_nonneg _] at h
  refine b.repr.injective ?_
  rw [map_zero]
  ext k
  by_cases hk : k ∈ (b.repr u).support
  · exact (mul_eq_zero.mp (h k hk)).elim star_eq_zero.mp id
  · simpa using hk

/-- **An orthonormal family is linearly independent**: a family `f` with
`basisInner b (f i) (f i') = δ_{i i'}`. -/
theorem linearIndependent_of_basisInner_eq_ite {η : Type*} [DecidableEq η]
    (b : Module.Basis κ ℂ M) {f : η → M}
    (hf : ∀ i i', basisInner b (f i) (f i') = if i = i' then 1 else 0) :
    LinearIndependent ℂ f := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := congrArg (basisInner b (f i)) hs
  simpa [map_sum, hf, hi] using h

/-- The coefficients of `P u` for an operator `P` that is diagonal in `b` with entries `0`
and `1`. -/
theorem repr_map_apply_of_basis (b : Module.Basis κ ℂ M) {p : κ → Prop} [DecidablePred p]
    {P : M →ₗ[ℂ] M} (hP : ∀ k, P (b k) = if p k then b k else 0) (u : M) (k : κ) :
    b.repr (P u) k = if p k then b.repr u k else 0 := by
  classical
  have h : (FunLike.evalLinearMap ℂ (κ →₀ ℂ) k ∘ₗ b.repr.toLinearMap ∘ₗ P : M →ₗ[ℂ] ℂ) =
      if p k then FunLike.evalLinearMap ℂ (κ →₀ ℂ) k ∘ₗ b.repr.toLinearMap else 0 := by
    refine b.ext fun j ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, hP, LinearEquiv.coe_toLinearMap]
    by_cases hj : p j <;> by_cases hk : p k <;> by_cases hjk : j = k <;>
      simp_all [FunLike.evalLinearMap_apply]
  have := LinearMap.congr_fun h u
  by_cases hk : p k
  · simpa [hk, FunLike.evalLinearMap_apply] using this
  · simpa [hk, FunLike.evalLinearMap_apply] using this

/-- **A linear map sending the basis `b` injectively to vectors of the basis `b'`, up to phases,
preserves inner products.** -/
theorem basisInner_map_of_basis {κ' M' : Type*} [AddCommGroup M'] [Module ℂ M']
    (b : Module.Basis κ ℂ M) (b' : Module.Basis κ' ℂ M') (W : M →ₗ[ℂ] M') {f : κ → κ'}
    {φ : κ → ℂ} (hf : Function.Injective f) (hφ : ∀ k, star (φ k) * φ k = 1)
    (hW : ∀ k, W (b k) = φ k • b' (f k)) (u v : M) :
    basisInner b' (W u) (W v) = basisInner b u v := by
  classical
  have h₁ : ∀ i, (basisInner b' (W (b i))).comp W = basisInner b (b i) := fun i ↦
    b.ext fun j ↦ by
      rw [LinearMap.comp_apply, hW, hW, map_smul, map_smulₛₗ, LinearMap.smul_apply,
        basisInner_basis, basisInner_basis, starRingEnd_apply, smul_eq_mul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simpa [mul_comm] using hφ i
      · simp [hij, hf.ne hij]
  have h₂ : ((basisInner b').flip (W v)).comp W = (basisInner b).flip v := b.ext fun i ↦ by
    rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply, ← h₁ i,
      LinearMap.comp_apply]
  exact LinearMap.congr_fun h₂ u

/-- **An operator diagonal in `b` with entries `0` and `1` is self-adjoint** for
`basisInner b`. -/
theorem basisInner_map_left (b : Module.Basis κ ℂ M) {p : κ → Prop} [DecidablePred p]
    {P : M →ₗ[ℂ] M} (hP : ∀ k, P (b k) = if p k then b k else 0) (u v : M) :
    basisInner b (P u) v = basisInner b u (P v) := by
  have hs : (b.repr (P u)).support ⊆ (b.repr u).support := fun k hk ↦ by
    rw [Finsupp.mem_support_iff, repr_map_apply_of_basis b hP] at hk
    rw [Finsupp.mem_support_iff]
    intro h
    simp [h] at hk
  rw [basisInner_eq_sum b hs, basisInner_eq_sum b subset_rfl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [repr_map_apply_of_basis b hP, repr_map_apply_of_basis b hP]
  split_ifs <;> simp

/-- The vectors of the basis `DFinsupp.basis b` of `Π₀ i, M i` are the vectors of the bases
`b i` placed in the summand `i`. -/
theorem dfinsuppBasis_apply {ι : Type*} [DecidableEq ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] {η : ι → Type*}
    (b : ∀ i, Module.Basis (η i) ℂ (N i)) (k : Σ i, η i) :
    DFinsupp.basis b k = DFinsupp.single k.1 (b k.1 k.2) := by
  rw [DFinsupp.basis, Module.Basis.coe_ofRepr]
  simp

/-- **The inner product of a direct sum** for the union `DFinsupp.basis b` of bases `b i` of the
summands is the sum over the summands of their inner products: `⟨u, v⟩ = Σ_i ⟨u_i, v_i⟩`. -/
theorem basisInner_dfinsuppBasis {ι : Type*} [DecidableEq ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] [∀ i (x : N i), Decidable (x ≠ 0)]
    {η : ι → Type*} (b : ∀ i, Module.Basis (η i) ℂ (N i)) (u v : Π₀ i, N i) :
    basisInner (DFinsupp.basis b) u v = u.sum fun i x ↦ basisInner (b i) x (v i) := by
  have hrepr : ∀ (w : Π₀ i, N i) (k : Σ i, η i),
      (DFinsupp.basis b).repr w k = (b k.1).repr (w k.1) k.2 := fun _ _ ↦ rfl
  rw [basisInner_eq_sum _ (s := u.support.sigma fun i ↦ ((b i).repr (u i)).support),
    Finset.sum_sigma, DFinsupp.sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [basisInner_eq_sum _ subset_rfl]
    simp only [hrepr]
  · intro k hk
    rw [Finsupp.mem_support_iff, hrepr] at hk
    rw [Finset.mem_sigma, DFinsupp.mem_support_iff, Finsupp.mem_support_iff]
    exact ⟨fun h ↦ hk (by simp [h]), hk⟩

/-- The square of `1 / √|F|`, in `ℂ`. -/
theorem _root_.LGT.sq_inv_sqrt_card (F : Type*) [Fintype F] :
    (((√(Fintype.card F))⁻¹ : ℝ) : ℂ) * (((√(Fintype.card F))⁻¹ : ℝ) : ℂ) =
      (Fintype.card F : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

end ManyBody

namespace LGT

/-- The sign `±1` of a Boolean, `+1` for `true`. -/
def boolSign (a : Bool) : ℝ := if a then 1 else -1

theorem abs_boolSign (a : Bool) : |boolSign a| = 1 := by cases a <;> simp [boolSign]

end LGT

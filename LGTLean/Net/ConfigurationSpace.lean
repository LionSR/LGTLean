/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.QuasiLocal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Square-summable functions of the configuration and their local operators

Let `E` be a set of sites, finite or infinite, and let every site have the orthonormal basis `κ`,
finite or infinite. The configurations are the functions `x : E → κ`. On the Hilbert space
`ℓ²(E → κ)` with the orthonormal basis `|x⟩` we define the algebra `𝔄(A)` of the operators on the
sites of a finite set `A`: those whose matrix elements `⟨x|O|y⟩` vanish unless `x = y` outside `A`,
and depend on the restrictions of `x` and `y` to `A` only. For a finite set `E` this is the algebra
of the operators `O_A ⊗ 1`. The algebras form a net (`ManyBody.configNet`), whose quasi-local
algebra is the closure of their union.

For an infinite set `E` the Hilbert space `ℓ²(E → κ)` is not separable; it contains the vectors of
finite systems with an arbitrary fixed configuration outside, and serves only to realize the net.

An injective map `j : A → B` gives an isometry `ℓ²(A) → ℓ²(B)`, `|a⟩ ↦ |j a⟩`
(`ManyBody.embedL2`). For a finite set `A` the matrix of an operator `O` on `ℓ²(B)` between the
vectors `|j a⟩` is `ManyBody.compressMatrix`; its norm is at most that of `O`.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.embedL2` — the isometry of an injective map.
* `ManyBody.compressMatrix` — the matrix of an operator between finitely many basis vectors.
* `ManyBody.configNet` — the net of the operators on finitely many sites.

## Main results

* `ManyBody.mem_configNet_region_iff` — the local algebras in terms of matrix elements.
* `ManyBody.norm_compressMatrix_le`
-/

open Filter Topology
open scoped InnerProductSpace lp Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

/-! ### Basis vectors and injective maps -/

section Embed

open Classical in
/-- The basis vector `|a⟩` of `ℓ²(A)`. -/
def ketL2 {A : Type*} (a : A) : ℓ²(A, ℂ) := lp.single 2 a 1

variable {A B C : Type*}

open Classical in
theorem ketL2_apply (a b : A) : ketL2 a b = if b = a then (1 : ℂ) else 0 := by
  rw [ketL2, lp.single_apply]
  exact Pi.single_apply a (1 : ℂ) b

theorem inner_ketL2 (a : A) (f : ℓ²(A, ℂ)) : ⟪ketL2 a, f⟫_ℂ = f a := by
  classical
  rw [ketL2, lp.inner_single_left]
  simp

theorem orthonormal_ketL2 : Orthonormal ℂ (ketL2 : A → ℓ²(A, ℂ)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [inner_ketL2, ketL2_apply]

theorem hasSum_smul_ketL2 (f : ℓ²(A, ℂ)) : HasSum (fun a ↦ f a • ketL2 a) f := by
  classical
  refine (lp.hasSum_single (p := 2) (by simp) f).congr_fun fun a ↦ ?_
  ext b
  rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, lp.single_apply]
  by_cases h : b = a
  · subst h; simp
  · simp [h]

/-- Operators that agree on the basis vectors are equal. -/
theorem ext_ketL2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {S T : ℓ²(A, ℂ) →L[ℂ] F}
    (h : ∀ a, S (ketL2 a) = T (ketL2 a)) : S = T := by
  ext1 f
  have h1 := (hasSum_smul_ketL2 f).mapL S
  have h2 := (hasSum_smul_ketL2 f).mapL T
  refine h1.unique (h2.congr_fun fun a ↦ ?_)
  rw [map_smul, map_smul, h]

/-- **The isometry of an injective map**, `|a⟩ ↦ |j a⟩`. -/
def embedL2 (j : A ↪ B) : ℓ²(A, ℂ) →ₗᵢ[ℂ] ℓ²(B, ℂ) :=
  (orthonormal_ketL2.comp j j.injective).orthogonalFamily.linearIsometry

@[simp]
theorem embedL2_ketL2 (j : A ↪ B) (a : A) : embedL2 j (ketL2 a) = ketL2 (j a) := by
  classical
  rw [embedL2, ketL2]
  exact (OrthogonalFamily.linearIsometry_apply_single _ _).trans (by simp)

theorem inner_embedL2_ketL2 (j : A ↪ B) (a : A) (f : ℓ²(B, ℂ)) :
    ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap f a = f (j a) := by
  rw [← inner_ketL2, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, embedL2_ketL2, inner_ketL2]

theorem embedL2_apply_map (j : A ↪ B) (f : ℓ²(A, ℂ)) (a : A) : embedL2 j f (j a) = f a := by
  rw [← inner_ketL2, ← embedL2_ketL2, LinearIsometry.inner_map_map, inner_ketL2]

theorem embedL2_apply_of_notMem (j : A ↪ B) (f : ℓ²(A, ℂ)) {b : B} (hb : ∀ a, j a ≠ b) :
    embedL2 j f b = 0 := by
  classical
  rw [← inner_ketL2]
  have h := ((hasSum_smul_ketL2 f).mapL (embedL2 j).toContinuousLinearMap).mapL
    (innerSL ℂ (ketL2 b))
  refine h.unique (hasSum_zero.congr_fun fun a ↦ ?_)
  simp [inner_ketL2, ketL2_apply, (hb a).symm]

theorem embedL2_trans (j : A ↪ B) (i : B ↪ C) (f : ℓ²(A, ℂ)) :
    embedL2 i (embedL2 j f) = embedL2 (j.trans i) f :=
  DFunLike.congr_fun (ext_ketL2 (S := (embedL2 i).toContinuousLinearMap ∘L
    (embedL2 j).toContinuousLinearMap) (T := (embedL2 (j.trans i)).toContinuousLinearMap)
    fun a ↦ by simp) f

/-! ### Matrices between finitely many basis vectors -/

variable [Fintype A]

/-- **The matrix of an operator between the vectors `|j a⟩`.** -/
def compressMatrix (j : A ↪ B) (O : ℓ²(B, ℂ) →L[ℂ] ℓ²(B, ℂ)) : Matrix A A ℂ :=
  .of fun x y ↦ O (ketL2 (j y)) (j x)

omit [Fintype A] in
theorem compressMatrix_apply (j : A ↪ B) (O : ℓ²(B, ℂ) →L[ℂ] ℓ²(B, ℂ)) (x y : A) :
    compressMatrix j O x y = O (ketL2 (j y)) (j x) := rfl

/-- The vector with the finitely many components `φ`. -/
def finiteL2 (j : A ↪ B) (φ : A → ℂ) : ℓ²(B, ℂ) := ∑ a, φ a • ketL2 (j a)

theorem inner_finiteL2_left (j : A ↪ B) (φ : A → ℂ) (f : ℓ²(B, ℂ)) :
    ⟪finiteL2 j φ, f⟫_ℂ = star φ ⬝ᵥ fun a ↦ f (j a) := by
  simp only [finiteL2, sum_inner, inner_smul_left, inner_ketL2]
  rfl

theorem finiteL2_apply (j : A ↪ B) (φ : A → ℂ) (a : A) : finiteL2 j φ (j a) = φ a := by
  classical
  rw [← inner_ketL2, finiteL2, inner_sum]
  simp [inner_smul_right, inner_ketL2, ketL2_apply, j.injective.eq_iff]

theorem finiteL2_apply_of_notMem (j : A ↪ B) (φ : A → ℂ) {b : B} (hb : ∀ a, j a ≠ b) :
    finiteL2 j φ b = 0 := by
  classical
  rw [← inner_ketL2, finiteL2, inner_sum]
  simp [inner_smul_right, inner_ketL2, ketL2_apply, fun a ↦ (hb a).symm]

theorem norm_finiteL2 (j : A ↪ B) (φ : A → ℂ) : ‖finiteL2 j φ‖ = ‖WithLp.toLp 2 φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_finiteL2_left, EuclideanSpace.norm_sq_eq]
  simp only [finiteL2_apply, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change ((starRingEnd ℂ) (φ a) * φ a).re = _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem apply_finiteL2 (j : A ↪ B) (O : ℓ²(B, ℂ) →L[ℂ] ℓ²(B, ℂ)) (φ : A → ℂ) (a : A) :
    O (finiteL2 j φ) (j a) = (compressMatrix j O).mulVec φ a := by
  rw [← inner_ketL2, finiteL2, map_sum, inner_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [map_smul, inner_smul_right, inner_ketL2, compressMatrix_apply, mul_comm]

/-- The expectation value of the matrix is that of the operator. -/
theorem inner_finiteL2_apply (j : A ↪ B) (O : ℓ²(B, ℂ) →L[ℂ] ℓ²(B, ℂ)) (φ ψ : A → ℂ) :
    ⟪finiteL2 j φ, O (finiteL2 j ψ)⟫_ℂ = star φ ⬝ᵥ (compressMatrix j O).mulVec ψ := by
  rw [inner_finiteL2_left]
  simp only [apply_finiteL2]

/-- **The norm of the matrix is at most that of the operator.** -/
theorem norm_compressMatrix_le [DecidableEq A] (j : A ↪ B) (O : ℓ²(B, ℂ) →L[ℂ] ℓ²(B, ℂ)) :
    ‖compressMatrix j O‖ ≤ ‖O‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  obtain ⟨φ, rfl⟩ := (WithLp.equiv 2 _).symm.surjective f
  change ‖WithLp.toLp 2 ((compressMatrix j O).mulVec φ)‖ ≤ ‖O‖ * ‖WithLp.toLp 2 φ‖
  set ψ := (compressMatrix j O).mulVec φ with hψ
  rcases eq_or_ne ‖WithLp.toLp 2 ψ‖ 0 with h0 | h0
  · rw [h0]
    positivity
  have h1 : ‖WithLp.toLp 2 ψ‖ ^ 2 ≤ ‖WithLp.toLp 2 ψ‖ * (‖O‖ * ‖WithLp.toLp 2 φ‖) := by
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (finiteL2 j ψ) (O (finiteL2 j φ))
    rw [inner_finiteL2_apply, ← hψ] at h2
    have h3 : ‖star ψ ⬝ᵥ ψ‖ = ‖WithLp.toLp 2 ψ‖ ^ 2 := by
      have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 ψ)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h4
      change star ψ ⬝ᵥ ψ = _ at h4
      rw [h4, norm_pow]
      simp
    rw [h3, norm_finiteL2] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← norm_finiteL2 j φ]
    exact O.le_opNorm _
  rw [sq] at h1
  exact le_of_mul_le_mul_left h1 (lt_of_le_of_ne (norm_nonneg _) h0.symm)

end Embed

/-! ### Matrix elements of bounded operators -/

/-- The value of an operator as a sum over the matrix elements. -/
theorem _root_.LGT.hasSum_apply_ketL2 {X : Type*} (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ))
  (x : X) :
    HasSum (fun y ↦ ψ y * A (ketL2 y) x) (A ψ x) := by
  classical
  have h2 := lp.hasSum_single (p := 2) (by norm_num) ψ
  have h3 := (h2.mapL A).mapL (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
  refine h3.congr_fun fun z ↦ ?_
  have h4 : lp.single 2 z (ψ z) = ψ z • ketL2 z := by
    refine lp.ext (funext fun u ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply, lp.single_apply]
    by_cases hu : u = z
    · subst hu; simp
    · simp [hu]
  change _ = A (lp.single 2 z (ψ z)) x
  rw [h4, map_smul]
  rfl

/-- A value of `T ψ` that is not zero comes from a configuration in `ψ`. -/
theorem _root_.LGT.exists_ne_zero_of_apply_ne_zero {Z : Type*} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
  {ψ : ℓ²(Z, ℂ)}
    {x : Z} (h : T ψ x ≠ 0) : ∃ y, ψ y ≠ 0 ∧ T (ketL2 y) x ≠ 0 := by
  by_contra! h0
  have h1 := ((hasSum_smul_ketL2 ψ).mapL T).mapL (lp.evalCLM ℂ (fun _ : Z ↦ ℂ) 2 x)
  have h2 : HasSum (fun y ↦ (lp.evalCLM ℂ (fun _ : Z ↦ ℂ) 2 x) (T (ψ y • ketL2 y))) (0 : ℂ) := by
    refine hasSum_zero.congr_fun fun y ↦ ?_
    rw [map_smul, map_smul]
    change ψ y * T (ketL2 y) x = 0
    by_cases hy : ψ y = 0
    · rw [hy, zero_mul]
    · rw [h0 y hy, mul_zero]
  exact h (h1.unique h2)

/-- The matrix elements of the adjoint. -/
theorem _root_.LGT.ProductVacuum.star_ketL2_apply {X : Type*} (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
  (x y : X) :
    star O (ketL2 y) x = star (O (ketL2 x) y) := by
  rw [← inner_ketL2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_ketL2]
  rfl

/-! ### The net of the operators on finitely many sites -/

variable (E κ : Type*)

/-- The Hilbert space `ℓ²(E → κ)` of the square-summable functions of the configuration. -/
abbrev ConfigL2 : Type _ := ℓ²(E → κ, ℂ)

variable {E κ}

/-- The permutation of the configurations by permutations of the states of the sites. -/
def configPerm (π : E → Equiv.Perm κ) : (E → κ) ↪ (E → κ) :=
  ⟨fun x e ↦ π e (x e), fun _ _ h ↦ funext fun e ↦ (π e).injective (congrFun h e)⟩

/-- The projection onto the configurations with the state `a` at the site `e`. -/
def siteProjection (e : E) (a : κ) : ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  (embedL2 (Function.Embedding.subtype fun x : E → κ ↦ x e = a)).toContinuousLinearMap ∘L
    ContinuousLinearMap.adjoint
      (embedL2 (Function.Embedding.subtype fun x : E → κ ↦ x e = a)).toContinuousLinearMap

open Classical in
theorem siteProjection_apply (e : E) (a : κ) (f : ConfigL2 E κ) (x : E → κ) :
    siteProjection e a f x = if x e = a then f x else 0 := by
  rw [siteProjection, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  split_ifs with h
  · exact (embedL2_apply_map _ _ (⟨x, h⟩ : {x : E → κ // x e = a})).trans
      (inner_embedL2_ketL2 _ _ _)
  · exact embedL2_apply_of_notMem _ _ fun y hy ↦ h (hy ▸ y.property)

variable (E κ) in
/-- The operators on the sites outside `A` that generate: the permutations of the states of the
sites outside `A`, and the projections onto the states of a site outside `A`. -/
def configOutsideOperators (A : Finset E) : Set (ConfigL2 E κ →L[ℂ] ConfigL2 E κ) :=
  {U | ∃ π : E → Equiv.Perm κ, (∀ e ∈ A, π e = 1) ∧
    U = (embedL2 (configPerm π)).toContinuousLinearMap} ∪
  {U | ∃ e ∉ A, ∃ a, U = siteProjection e a}

/-- **The operators on the sites of `A`, by their matrix elements**: an operator commutes with the
operators on the other sites if and only if `⟨x|O|y⟩` vanishes unless `x = y` outside `A`, and
depends on the restrictions of `x` and `y` to `A` only. -/
theorem mem_centralizer_configOutsideOperators_iff {A : Finset E}
    {O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} :
    O ∈ Subalgebra.centralizer ℂ (configOutsideOperators E κ A) ↔
      (∀ x y : E → κ, (∃ e ∉ A, x e ≠ y e) → O (ketL2 y) x = 0) ∧
      ∀ x y x' y' : E → κ, (∀ e ∈ A, x e = x' e) → (∀ e ∈ A, y e = y' e) →
        (∀ e ∉ A, x e = y e) → (∀ e ∉ A, x' e = y' e) → O (ketL2 y) x = O (ketL2 y') x' := by
  classical
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨fun x y ⟨e, he, hne⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
    · have h1 := h _ (Or.inr ⟨e, he, y e, rfl⟩)
      have h2 : siteProjection e (y e) (ketL2 y) = ketL2 y := by
        ext z
        rw [siteProjection_apply, ketL2_apply]
        by_cases hz : z = y
        · simp [hz]
        · simp [hz]
      have h3 := congrArg (fun T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ ↦ T (ketL2 y) x) h1
      change siteProjection e (y e) (O (ketL2 y)) x = O (siteProjection e (y e) (ketL2 y)) x at h3
      rw [h2, siteProjection_apply, ite_eq_right hne] at h3
      exact h3.symm
    · set π : E → Equiv.Perm κ := fun e ↦ if e ∈ A then 1 else Equiv.swap (x e) (x' e) with hπ
      have h1 := h _ (Or.inl ⟨π, fun e he ↦ ite_eq_left he, rfl⟩)
      have hx' : configPerm π x = x' := funext fun e ↦ by
        change π e (x e) = x' e
        by_cases he : e ∈ A
        · simp [hπ, he, hx e he]
        · simp [hπ, he]
      have hy' : configPerm π y = y' := funext fun e ↦ by
        change π e (y e) = y' e
        by_cases he : e ∈ A
        · simp [hπ, he, hy e he]
        · simp [hπ, he, ← hxy e he, ← hxy' e he]
      have h3 := congrArg (fun T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ ↦ T (ketL2 y) x') h1
      change embedL2 (configPerm π) (O (ketL2 y)) x' =
        O (embedL2 (configPerm π) (ketL2 y)) x' at h3
      rw [embedL2_ketL2, hy', ← hx', embedL2_apply_map, hx'] at h3
      exact h3
  · rintro ⟨h0, h1⟩ U (⟨π, hπ, rfl⟩ | ⟨e, he, a, rfl⟩)
    · refine ext_ketL2 fun y ↦ ?_
      ext x
      change embedL2 (configPerm π) (O (ketL2 y)) x = O (embedL2 (configPerm π) (ketL2 y)) x
      obtain ⟨z, rfl⟩ : ∃ z, configPerm π z = x :=
        ⟨fun e ↦ (π e).symm (x e), funext fun e ↦ (π e).apply_symm_apply _⟩
      rw [embedL2_ketL2, embedL2_apply_map]
      by_cases hzy : ∀ e ∉ A, z e = y e
      · refine h1 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) hzy fun e he ↦ ?_
        · change z e = π e (z e)
          rw [hπ e he]
          rfl
        · change y e = π e (y e)
          rw [hπ e he]
          rfl
        · exact congrArg (π e) (hzy e he)
      · push Not at hzy
        obtain ⟨e, he, hne⟩ := hzy
        rw [h0 _ _ ⟨e, he, hne⟩, h0 _ _ ⟨e, he, fun h ↦ hne ((π e).injective h)⟩]
    · refine ext_ketL2 fun y ↦ ?_
      ext x
      change siteProjection e a (O (ketL2 y)) x = O (siteProjection e a (ketL2 y)) x
      have h2 : siteProjection e a (ketL2 y) = if y e = a then ketL2 y else 0 := by
        ext z
        rw [siteProjection_apply, ketL2_apply]
        by_cases hz : z = y
        · subst hz
          split_ifs <;> simp_all [ketL2_apply]
        · split_ifs <;> simp [ketL2_apply, hz]
      rw [h2, siteProjection_apply]
      by_cases hxy : x e = y e
      · rw [hxy]
        split_ifs <;> simp
      · rw [h0 x y ⟨e, he, hxy⟩]
        split_ifs <;> simp [h0 x y ⟨e, he, hxy⟩]

/-- The matrix elements of a product of operators on disjoint sets of sites. -/
private theorem mul_apply_of_disjoint {A A' : Finset E} (hA : Disjoint A A')
    {O O' : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hO : O ∈ Subalgebra.centralizer ℂ (configOutsideOperators E κ A))
    (hO' : O' ∈ Subalgebra.centralizer ℂ (configOutsideOperators E κ A'))
    (x y : E → κ) [DecidableEq E] :
    O (O' (ketL2 y)) x = O (ketL2 (A.piecewise y x)) x * O' (ketL2 y) (A.piecewise y x) := by
  rw [mem_centralizer_configOutsideOperators_iff] at hO hO'
  have h1 := ((hasSum_smul_ketL2 (O' (ketL2 y))).mapL O).mapL (innerSL ℂ (ketL2 x))
  simp only [innerSL_apply_apply, inner_ketL2, map_smul, smul_eq_mul] at h1
  refine h1.unique ?_
  rw [mul_comm]
  refine hasSum_single _ fun z hz ↦ ?_
  by_cases h2 : ∀ e ∉ A, x e = z e
  · obtain ⟨e, he⟩ := Function.ne_iff.1 hz
    have he' : e ∈ A := by
      by_contra h
      rw [Finset.piecewise_eq_of_notMem _ _ _ h] at he
      exact he (h2 e h).symm
    rw [Finset.piecewise_eq_of_mem _ _ _ he'] at he
    rw [hO'.1 z y ⟨e, Finset.disjoint_left.1 hA he', he⟩, zero_mul]
  · push Not at h2
    rw [hO.1 x z h2, mul_zero]

variable (E κ) in
/-- **The net of the operators on finitely many sites** in the bounded operators on `ℓ²(E → κ)`. -/
def configNet : LocalNet ℂ E (ConfigL2 E κ →L[ℂ] ConfigL2 E κ) where
  region A := Subalgebra.centralizer ℂ (configOutsideOperators E κ A)
  mono A A' h := Subalgebra.centralizer_le _ _ _ (by
    rintro U (⟨π, hπ, rfl⟩ | ⟨e, he, a, rfl⟩)
    · exact Or.inl ⟨π, fun e he ↦ hπ e (h he), rfl⟩
    · exact Or.inr ⟨e, fun he' ↦ he (h he'), a, rfl⟩)
  commute_of_disjoint A A' h O hO O' hO' := by
    classical
    refine ext_ketL2 fun y ↦ ?_
    ext x
    change O (O' (ketL2 y)) x = O' (O (ketL2 y)) x
    rw [mul_apply_of_disjoint h hO hO', mul_apply_of_disjoint h.symm hO' hO]
    rw [mem_centralizer_configOutsideOperators_iff] at hO hO'
    by_cases hxy : ∀ e, e ∉ A → e ∉ A' → x e = y e
    · rw [mul_comm]
      have hd := fun e (he : e ∈ A) ↦ Finset.disjoint_left.1 h he
      have hd' := fun e (he : e ∈ A') ↦ Finset.disjoint_right.1 h he
      congr 1
      · refine hO'.2 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_) fun e he ↦ ?_
        · simp [hd' e he]
        · simp [he]
        · by_cases he' : e ∈ A <;> simp [he', hxy e, he]
        · simp [he]
      · refine hO.2 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_) fun e he ↦ ?_
        · simp [hd e he]
        · simp [he]
        · simp [he]
        · by_cases he' : e ∈ A' <;> simp [he', hxy e, he]
    · push Not at hxy
      obtain ⟨e, he, he', hne⟩ := hxy
      rw [hO'.1 _ y ⟨e, he', by simpa [he] using hne⟩, mul_zero,
        hO.1 _ y ⟨e, he, by simpa [he'] using hne⟩, mul_zero]

/-- **The local algebras in terms of matrix elements.** -/
theorem mem_configNet_region_iff {A : Finset E} {O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} :
    O ∈ (configNet E κ).region A ↔
      (∀ x y : E → κ, (∃ e ∉ A, x e ≠ y e) → O (ketL2 y) x = 0) ∧
      ∀ x y x' y' : E → κ, (∀ e ∈ A, x e = x' e) → (∀ e ∈ A, y e = y' e) →
        (∀ e ∉ A, x e = y e) → (∀ e ∉ A, x' e = y' e) → O (ketL2 y) x = O (ketL2 y') x' :=
  mem_centralizer_configOutsideOperators_iff

/-- The matrix elements of a product of operators on disjoint sets of sites: there is one
intermediate configuration. -/
theorem configNet_mul_apply [DecidableEq E] {A A' : Finset E} (hA : Disjoint A A')
    {O O' : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hO : O ∈ (configNet E κ).region A)
    (hO' : O' ∈ (configNet E κ).region A') (x y : E → κ) :
    (O * O') (ketL2 y) x = O (ketL2 (A.piecewise y x)) x * O' (ketL2 y) (A.piecewise y x) :=
  mul_apply_of_disjoint hA hO hO' x y

/-! ### Relabelling the sites -/

section Relabel

variable {E E' κ : Type*}

variable (κ) in
/-- The configurations after a relabelling of the sites. -/
def configRelabel (e : E ≃ E') : (E → κ) ↪ (E' → κ) :=
  ⟨fun x ↦ x ∘ e.symm, fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (e i)⟩

/-- **The operator after a relabelling of the sites**, `U O U*` for the unitary `U` of the
relabelling. -/
def relabelOperator (e : E ≃ E') (O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) :
    ConfigL2 E' κ →L[ℂ] ConfigL2 E' κ :=
  (embedL2 (configRelabel κ e)).toContinuousLinearMap ∘L O ∘L
    ContinuousLinearMap.adjoint (embedL2 (configRelabel κ e)).toContinuousLinearMap

theorem adjoint_embedL2_apply {A B : Type*} (j : A ↪ B) (f : ℓ²(A, ℂ)) :
    ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap (embedL2 j f) = f := by
  ext a
  rw [inner_embedL2_ketL2, embedL2_apply_map]

theorem relabelOperator_embedL2 (e : E ≃ E') (O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ)
    (f : ConfigL2 E κ) :
    relabelOperator e O (embedL2 (configRelabel κ e) f) = embedL2 (configRelabel κ e) (O f) := by
  rw [relabelOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    adjoint_embedL2_apply]
  rfl

/-- The matrix elements after a relabelling. -/
theorem relabelOperator_ketL2_apply (e : E ≃ E') (O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ)
    (x y : E' → κ) : relabelOperator e O (ketL2 y) x = O (ketL2 (y ∘ e)) (x ∘ e) := by
  have h : ∀ z : E' → κ, configRelabel κ e (z ∘ e) = z := fun z ↦ by
    funext i
    change z (e (e.symm i)) = z i
    rw [e.apply_symm_apply]
  conv_lhs => rw [← h y, ← h x]
  rw [← embedL2_ketL2, relabelOperator_embedL2, embedL2_apply_map]

/-- A relabelling moves the operators on `A` to the operators on the image of `A`. -/
theorem relabelOperator_mem (e : E ≃ E') {A : Finset E} {O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hO : O ∈ (configNet E κ).region A) :
    relabelOperator e O ∈ (configNet E' κ).region (A.map e.toEmbedding) := by
  rw [mem_configNet_region_iff] at hO ⊢
  have hmem : ∀ i, e i ∈ A.map e.toEmbedding ↔ i ∈ A := fun i ↦
    Finset.mem_map' e.toEmbedding
  refine ⟨fun x y ⟨i, hi, hxy⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [relabelOperator_ketL2_apply]
    refine hO.1 _ _ ⟨e.symm i, fun h ↦ hi ?_, by simpa using hxy⟩
    rw [← e.apply_symm_apply i]
    exact (hmem _).2 h
  · rw [relabelOperator_ketL2_apply, relabelOperator_ketL2_apply]
    exact hO.2 _ _ _ _ (fun i hi ↦ hx _ ((hmem i).2 hi)) (fun i hi ↦ hy _ ((hmem i).2 hi))
      (fun i hi ↦ hxy _ fun h ↦ hi ((hmem i).1 h)) fun i hi ↦ hxy' _ fun h ↦ hi ((hmem i).1 h)

end Relabel

end ManyBody

end

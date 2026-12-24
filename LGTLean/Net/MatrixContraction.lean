/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Contractions among the matrices over a C⋆-algebra

A matrix `W = (W_{ab})` of elements of a C⋆-algebra `A` acts on the Hilbert module `Aⁿ` and has an
operator norm there (`CStarMatrix`). This file is about the matrices of norm at most one, such as a
unitary matrix of operators and its compressions. Products of contractions are contractions, the
trace of a contraction has norm at most `n`, and so has `Σ_{ab} c_a W_{ab} d_b` for elements of norm
at most one: the bounds are linear in `n`, while the entries alone would give `n^k` for a product of
`k` factors.

The norm of `CStarMatrix` is stated for a C⋆-algebra with its order. It does not depend on the
choice; `Matrix.IsContraction` uses the spectral order, so that no order appears in the statements.

The file states no gauge theory; it belongs in QICLean.

## Main definitions

* `Matrix.IsContraction` — the operator norm on `Aⁿ` is at most one.

## Main results

* `Matrix.IsContraction.one`, `Matrix.IsContraction.mul`, `Matrix.IsContraction.conjTranspose`.
* `Matrix.IsContraction.norm_trace_le`, `Matrix.IsContraction.norm_dotProduct_mulVec_le`.
* `Matrix.isContraction_of_blocks` — the blocks of a complex matrix of norm at most one.
* `Matrix.isContraction_of_starAlgHom` — the image of a matrix of norm at most one under a
  homomorphism of C⋆-algebras.
-/

open Finset

noncomputable section

namespace Matrix

variable {n A : Type*} [Fintype n] [CStarAlgebra A]

/-- **A contraction** among the matrices over a C⋆-algebra: the operator norm of the matrix on the
Hilbert module `Aⁿ` is at most one. -/
def IsContraction (W : Matrix n n A) : Prop :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  ‖CStarMatrix.ofMatrix W‖ ≤ 1

theorem isContraction_of_starAlgHom {B : Type*} [CStarAlgebra B]
    (φ : B →⋆ₙₐ[ℂ] CStarMatrix n n A) {M : B} (hM : ‖M‖ ≤ 1) {W : Matrix n n A}
    (h : φ M = CStarMatrix.ofMatrix W) : W.IsContraction := by
  classical
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  change ‖CStarMatrix.ofMatrix W‖ ≤ 1
  rw [← h]
  exact (NonUnitalStarAlgHom.norm_apply_le φ M).trans hM

open scoped Matrix.Norms.L2Operator in
/-- **Blocks of a contraction**: if `L` is a homomorphism of the matrices over `X` into `A` and `M`
is a contraction on `ℂⁿ ⊗ ℂ^X`, the matrix of the images of the `X × X` blocks of `M` is a
contraction. -/
theorem isContraction_of_blocks {X : Type*} [Fintype X] [DecidableEq X] [DecidableEq n]
    (L : Matrix X X ℂ →⋆ₙₐ[ℂ] A) {M : Matrix (n × X) (n × X) ℂ} (hM : ‖M‖ ≤ 1) :
    (Matrix.of fun a b ↦ L (M.submatrix (a, ·) (b, ·))).IsContraction := by
  let φ : Matrix (n × X) (n × X) ℂ →⋆ₙₐ[ℂ] CStarMatrix n n A :=
    { toFun M := CStarMatrix.ofMatrix (Matrix.of fun a b ↦ L (M.submatrix (a, ·) (b, ·)))
      map_smul' c M := by
        ext a b
        exact map_smul L c _
      map_zero' := by
        ext a b
        exact map_zero L
      map_add' M M' := by
        ext a b
        exact map_add L _ _
      map_mul' M M' := by
        ext a b
        rw [CStarMatrix.mul_apply]
        change L _ = ∑ c, L _ * L _
        simp only [← map_mul, ← map_sum]
        congr 1
        ext x y
        rw [Matrix.sum_apply, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        rfl
      map_star' M := by
        ext a b
        rw [CStarMatrix.star_apply]
        change L _ = star (L _)
        rw [← map_star]
        rfl }
  exact isContraction_of_starAlgHom φ hM rfl

namespace IsContraction

variable {W W' : Matrix n n A}

theorem one [DecidableEq n] : (1 : Matrix n n A).IsContraction := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  change ‖(1 : CStarMatrix n n A)‖ ≤ 1
  rcases subsingleton_or_nontrivial (CStarMatrix n n A) with h | h
  · rw [Subsingleton.elim (1 : CStarMatrix n n A) 0, norm_zero]
    exact zero_le_one
  · exact CStarRing.norm_one.le

theorem mul (h : W.IsContraction) (h' : W'.IsContraction) : (W * W').IsContraction := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  exact (norm_mul_le (CStarMatrix.ofMatrix W) (CStarMatrix.ofMatrix W')).trans
    ((mul_le_mul h h' (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- The adjoint of a contraction is a contraction. -/
theorem conjTranspose (h : W.IsContraction) : W.conjTranspose.IsContraction := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  exact (norm_star (CStarMatrix.ofMatrix W)).trans_le h

theorem norm_apply_le (h : W.IsContraction) (a b : n) : ‖W a b‖ ≤ 1 := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  exact (CStarMatrix.norm_entry_le_norm (M := CStarMatrix.ofMatrix W)).trans h

/-- **The trace of a contraction** has norm at most the number of rows. -/
theorem norm_trace_le (h : W.IsContraction) : ‖W.trace‖ ≤ Fintype.card n :=
  (norm_sum_le_of_le _ fun a _ ↦ h.norm_apply_le a a).trans_eq (by simp)

open WithCStarModule in
/-- **A contraction between a row and a column** of elements of norm at most one:
`‖Σ_{ab} c_a W_{ab} d_b‖ ≤ n`. -/
theorem norm_dotProduct_mulVec_le (h : W.IsContraction) {c d : n → A} (hc : ∀ a, ‖c a‖ ≤ 1)
    (hd : ∀ a, ‖d a‖ ≤ 1) : ‖c ⬝ᵥ W *ᵥ d‖ ≤ Fintype.card n := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have key : ∀ x : n → A, (∀ a, ‖x a‖ ≤ 1) →
      ‖((equiv A (n → A)).symm x : C⋆ᵐᵒᵈ(A, n → A))‖ ≤ √(Fintype.card n) := fun x hx ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [CStarModule.norm_sq_eq A, pi_inner]
    refine (norm_sum_le_of_le (n := fun _ ↦ 1) _ fun a _ ↦ ?_).trans_eq (by simp)
    rw [WithCStarModule.inner_def]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    exact (mul_le_mul (hx a) (hx a) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h1 : c ⬝ᵥ W *ᵥ d = inner A ((equiv A (n → A)).symm (star d) : C⋆ᵐᵒᵈ(A, n → A))
      (CStarMatrix.toCLM (CStarMatrix.ofMatrix W) ((equiv A (n → A)).symm c)) := by
    rw [CStarMatrix.toCLM_apply, pi_inner, dotProduct_mulVec, dotProduct]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [WithCStarModule.inner_def]
    exact congrArg (_ * ·) (star_star (d a)).symm
  rw [h1]
  have h2 := (CStarMatrix.toCLM (CStarMatrix.ofMatrix W)).le_opNorm
    ((equiv A (n → A)).symm c)
  have h3 : ‖CStarMatrix.toCLM (CStarMatrix.ofMatrix W)‖ ≤ 1 := h
  calc _ ≤ _ := CStarModule.norm_inner_le (C⋆ᵐᵒᵈ(A, n → A))
    _ ≤ √(Fintype.card n) * (1 * √(Fintype.card n)) :=
      mul_le_mul (key _ fun a ↦ (norm_star _).trans_le (hd a))
        (h2.trans (mul_le_mul h3 (key c hc) (norm_nonneg _) zero_le_one)) (norm_nonneg _)
        (Real.sqrt_nonneg _)
    _ = Fintype.card n := by rw [one_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end IsContraction

end Matrix

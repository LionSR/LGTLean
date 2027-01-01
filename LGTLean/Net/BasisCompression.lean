/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Adjoint
import LGTLean.Net.Leakage.Generator
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The compression of operators to a finite part of a basis

Let `b` be a basis of a complex vector space `M`, indexed by `κ`, and `ι : X → κ` an injective map
from a finite set. The compression of an operator `T` on `M` is the operator on the functions on `X`
with the matrix elements `⟨x|T'|y⟩ = ⟨b_{ι x}|T|b_{ι y}⟩` (`ManyBody.basisCompression`). It is
multiplicative on products one of whose factors preserves both the span of `b_{ι x}`, `x ∈ X`, and
that of the other basis vectors (`ManyBody.PreservesRange`), which is what a truncation needs from
the symmetries.

If `b` is orthonormal and `W` is a matrix of operators with `W† W = 1`, the matrix of the
compressions of its entries has operator norm at most one.

The file states no gauge theory; it belongs in QICLean.

## Main definitions

* `ManyBody.basisCompression`, `ManyBody.PreservesRange`.

## Main results

* `ManyBody.basisCompression_mul_of_left`, `ManyBody.basisCompression_mul_of_right`.
* `ManyBody.l2_opNorm_basisCompression_le_one`.
-/

noncomputable section

namespace ManyBody

open LGT

variable {κ M X : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M) {ι : X → κ}
  (hι : Function.Injective ι)

variable (ι) in
/-- The combination of the basis vectors `b_{ι x}` with given coefficients. -/
def basisEmbedding : (X →₀ ℂ) →ₗ[ℂ] M := Finsupp.linearCombination ℂ (b ∘ ι)

/-- The coefficients of a vector at the indices `ι x`. -/
def basisRestriction : M →ₗ[ℂ] (X →₀ ℂ) := Finsupp.lcomapDomain ι hι ∘ₗ b.repr.toLinearMap

/-- **The compression of an operator** to the span of the basis vectors `b_{ι x}`. -/
def basisCompression : Module.End ℂ M →ₗ[ℂ] Module.End ℂ (X →₀ ℂ) where
  toFun T := basisRestriction b hι ∘ₗ T ∘ₗ basisEmbedding b ι
  map_add' T T' := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c T := by rw [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem basisEmbedding_single (x : X) (c : ℂ) :
    basisEmbedding b ι (Finsupp.single x c) = c • b (ι x) :=
  Finsupp.linearCombination_single ..

theorem basisRestriction_apply (m : M) (x : X) : basisRestriction b hι m x = b.repr m (ι x) :=
  rfl

theorem basisCompression_single_apply (T : Module.End ℂ M) (x y : X) :
    basisCompression b hι T (Finsupp.single y 1) x = b.repr (T (b (ι y))) (ι x) := by
  change basisRestriction b hι (T (basisEmbedding b ι (Finsupp.single y 1))) x = _
  rw [basisEmbedding_single, one_smul, basisRestriction_apply]

include hι in
theorem repr_basisEmbedding (f : X →₀ ℂ) (x : X) :
    b.repr (basisEmbedding b ι f) (ι x) = f x := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single y c =>
    rw [basisEmbedding_single, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : y = x
    · simp [h]
    · simp [Ne.symm h, hι.ne (Ne.symm h)]

@[simp]
theorem basisCompression_one : basisCompression b hι (1 : Module.End ℂ M) = 1 :=
  LinearMap.ext fun f ↦ Finsupp.ext fun x ↦ repr_basisEmbedding b hι f x

variable (ι) in
/-- `A` maps the span of the basis vectors `b_{ι x}` and the span of the other basis vectors into
themselves. -/
def PreservesRange (A : Module.End ℂ M) : Prop :=
  ∀ k r, b.repr (A (b k)) r ≠ 0 → (k ∈ Set.range ι ↔ r ∈ Set.range ι)

variable {b}

private theorem embedding_restriction {m : M} (h : ∀ r ∉ Set.range ι, b.repr m r = 0) :
    basisEmbedding b ι (basisRestriction b hι m) = m := by
  refine b.ext_elem fun r ↦ ?_
  by_cases hr : r ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hr
    rw [repr_basisEmbedding b hι, basisRestriction_apply]
  · rw [h r hr]
    generalize basisRestriction b hι m = f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single y c =>
      rw [basisEmbedding_single, map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (fun h' ↦ hr ⟨y, h'.symm⟩), smul_zero]

/-- The compression of `A T` if `A` preserves the two spans. -/
theorem basisCompression_mul_of_left {A : Module.End ℂ M} (hA : PreservesRange b ι A)
    (T : Module.End ℂ M) :
    basisCompression b hι (A * T) = basisCompression b hι A * basisCompression b hι T := by
  have h : basisRestriction b hι ∘ₗ A =
      basisRestriction b hι ∘ₗ A ∘ₗ basisEmbedding b ι ∘ₗ basisRestriction b hι := by
    refine b.ext fun k ↦ ?_
    simp only [LinearMap.comp_apply]
    by_cases hk : k ∈ Set.range ι
    · rw [embedding_restriction hι fun r hr ↦ ?_]
      rw [b.repr_self, Finsupp.single_eq_of_ne fun h ↦ hr (by rwa [h])]
    · have h1 : basisRestriction b hι (b k) = 0 := Finsupp.ext fun x ↦ by
        rw [basisRestriction_apply, b.repr_self,
          Finsupp.single_eq_of_ne fun h ↦ hk ⟨x, h⟩, Finsupp.zero_apply]
      rw [h1, map_zero, map_zero, map_zero]
      refine Finsupp.ext fun x ↦ ?_
      rw [basisRestriction_apply]
      by_contra hx
      exact hk ((hA k _ hx).mpr ⟨x, rfl⟩)
  exact congrArg (· ∘ₗ (T ∘ₗ basisEmbedding b ι)) h

/-- The compression of `T A` if `A` preserves the two spans. -/
theorem basisCompression_mul_of_right {A : Module.End ℂ M} (hA : PreservesRange b ι A)
    (T : Module.End ℂ M) :
    basisCompression b hι (T * A) = basisCompression b hι T * basisCompression b hι A := by
  have h : A ∘ₗ basisEmbedding b ι =
      basisEmbedding b ι ∘ₗ basisRestriction b hι ∘ₗ A ∘ₗ basisEmbedding b ι := by
    refine Finsupp.lhom_ext fun y c ↦ ?_
    simp only [LinearMap.comp_apply]
    refine (embedding_restriction hι fun r hr ↦ ?_).symm
    rw [basisEmbedding_single, map_smul, map_smul, Finsupp.smul_apply]
    by_contra hr'
    exact hr ((hA _ r (right_ne_zero_of_smul hr')).mp ⟨y, rfl⟩)
  exact congrArg ((basisRestriction b hι ∘ₗ T) ∘ₗ ·) h

/-- The compressions of adjoint operators have adjoint matrices. -/
theorem basisCompression_adjoint {A B : Module.End ℂ M} (h : IsAdjoint b A B) (x y : X) :
    basisCompression b hι B (Finsupp.single y 1) x =
      star (basisCompression b hι A (Finsupp.single x 1) y) := by
  rw [basisCompression_single_apply, basisCompression_single_apply]
  exact (isAdjoint_iff.mp h _ _).symm

open scoped Matrix.Norms.L2Operator in
/-- **The compression of a unitary matrix of operators is a contraction**: if `W† W = 1`, the matrix
with the entries `⟨b_{ι x}|W_{ij}|b_{ι y}⟩` has operator norm at most one. -/
theorem l2_opNorm_basisCompression_le_one [Fintype X] [DecidableEq X] {n : Type*} [Fintype n]
    [DecidableEq n] {W W' : Matrix n n (Module.End ℂ M)}
    (h : ∀ i j, IsAdjoint b (W i j) (W' j i)) (h1 : W' * W = 1) :
    ‖(Matrix.of fun p q ↦ basisCompression b hι (W p.1 q.1) (Finsupp.single q.2 1) p.2 :
      Matrix (n × X) (n × X) ℂ)‖ ≤ 1 := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  set w : n → (X →₀ ℂ) := fun j ↦ Finsupp.equivFunOnFinite.symm fun x ↦ v (j, x) with hw
  have hrange : ∀ (f : X →₀ ℂ), ‖toL2 b (basisEmbedding b ι f)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
    intro f
    rw [norm_toL2_sq (b := b) _ (Finset.univ.map ⟨ι, hι⟩) ?_, Finset.sum_map]
    · exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Function.Embedding.coeFn_mk, repr_basisEmbedding b hι]
    · intro r hr
      by_contra hr'
      have hr'' : r ∉ Set.range ι := by simpa using hr'
      refine Finsupp.mem_support_iff.mp hr ?_
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [map_add, map_add, Finsupp.add_apply]
        by_cases hf' : b.repr (basisEmbedding b ι f) r = 0
        · by_cases hg' : b.repr (basisEmbedding b ι g) r = 0
          · rw [hf', hg', add_zero]
          · exact absurd (hg (Finsupp.mem_support_iff.mpr hg')) hg'
        · exact absurd (hf (Finsupp.mem_support_iff.mpr hf')) hf'
      | single y c =>
        rw [basisEmbedding_single, map_smul, b.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne (fun h' ↦ hr'' ⟨y, h'.symm⟩), smul_zero]
  have key := sum_norm_sq_mulVec h h1 fun j ↦ basisEmbedding b ι (w j)
  have h2 : ∑ j, ‖toL2 b (basisEmbedding b ι (w j))‖ ^ 2 = ∑ j, ∑ x, ‖v (j, x)‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ hrange _
  rw [← h2, ← key]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set m := ∑ j, W i j (basisEmbedding b ι (w j)) with hm
  have h3 : ∀ x, (Matrix.toEuclideanLin (𝕜 := ℂ) (Matrix.of fun p q ↦
      basisCompression b hι (W p.1 q.1) (Finsupp.single q.2 1) p.2 :
        Matrix (n × X) (n × X) ℂ) v) (i, x) = b.repr m (ι x) := by
    intro x
    rw [Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    rw [hm, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h4 : basisEmbedding b ι (w j) = ∑ y, v (j, y) • b (ι y) := by
      rw [basisEmbedding, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      rfl
    rw [h4, map_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [basisCompression_single_apply, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      mul_comm]
  have h5 : ∑ x, ‖b.repr m (ι x)‖ ^ 2 ≤ ‖toL2 b m‖ ^ 2 := by
    rw [norm_toL2_sq (b := b) m ((b.repr m).support ∪ Finset.univ.map ⟨ι, hι⟩)
      Finset.subset_union_left]
    refine (Finset.sum_map Finset.univ ⟨ι, hι⟩ fun k ↦ ‖b.repr m k‖ ^ 2).symm.trans_le ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ sq_nonneg _
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) h5
  exact congrArg (‖·‖ ^ 2) (h3 x)

end ManyBody

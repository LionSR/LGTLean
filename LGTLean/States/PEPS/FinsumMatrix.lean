/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic

/-!
# Matrices with infinite index sets and finite rows

The bookkeeping behind contractions of tensor networks whose legs may carry infinitely many
labels. A matrix is a function of two indices; it is *row finite* when every row has finitely
many nonzero entries, and *column finite* when its transpose is row finite. All sums are the
finite-support sums `∑ᶠ` of Mathlib, and every manipulation of them is justified by a finiteness
condition on the entries. The matrix of a linear operator on finitely supported wave functions is
column finite, and that of its transpose, acting on the coefficients of formal states, is row
finite.

For finite index sets the products defined here are the matrix products of Mathlib
(`LGT.finMul_eq_mul`, `LGT.sandwich_eq_mul`) and every finiteness condition holds
(`LGT.RowFinite.of_finite`).

Nothing here mentions gauge theory. The file belongs in QICLean, and stays here until its
interface is used by a second consumer.

## Main definitions

* `LGT.RowFinite` — every row has finitely many nonzero entries.
* `LGT.finMul` — the product of two matrices, by finite-support sums.
* `LGT.sandwich` — the product `X B Y` of three matrices, summed over the two indices of `B`.

## Main results

* `LGT.finsum_comm_of_finite` — exchange of two finite-support sums.
* `LGT.finsum_comp_injective` — restriction of a finite-support sum to a set of indices.
* `LGT.prod_finsum` — the product of finitely many finite-support sums.
* `LGT.sandwich_sandwich` — `Y (X B X') Y' = (Y X) B (X' Y')`.
-/

namespace LGT

open Function

/-! ### Finite-support sums -/

section Finsum

variable {α β M : Type*} [AddCommMonoid M]

/-- Pairs whose first entry lies in a finite set and whose second entry lies in a finite set
depending on the first. -/
theorem finite_pairs {S : Set α} {T : α → Set β} (hS : S.Finite) (hT : ∀ a ∈ S, (T a).Finite) :
    {p : α × β | p.1 ∈ S ∧ p.2 ∈ T p.1}.Finite :=
  (hS.biUnion fun a ha ↦ (hT a ha).image (Prod.mk a)).subset fun p hp ↦
    Set.mem_biUnion hp.1 ⟨p.2, hp.2, rfl⟩

/-- **Exchange of two finite-support sums**, when finitely many pairs contribute. -/
theorem finsum_comm_of_finite (f : α → β → M) (h : {p : α × β | f p.1 p.2 ≠ 0}.Finite) :
    ∑ᶠ a, ∑ᶠ b, f a b = ∑ᶠ b, ∑ᶠ a, f a b := by
  rw [← finsum_curry (fun p : α × β ↦ f p.1 p.2) h,
    ← finsum_curry (fun p : β × α ↦ f p.2 p.1) ?_]
  · exact (finsum_comp_equiv (Equiv.prodComm β α) (f := fun p : α × β ↦ f p.1 p.2)).symm
  · exact h.preimage (Equiv.prodComm β α).injective.injOn

/-- A finite-support sum along an injective map that reaches every index with a nonzero term. -/
theorem finsum_comp_injective {f : α → β} (hf : Injective f) (g : β → M)
    (hg : support g ⊆ Set.range f) : ∑ᶠ a, g (f a) = ∑ᶠ b, g b := by
  rw [← finsum_mem_range hf, ← finsum_mem_univ g]
  exact finsum_mem_inter_support_eq' _ _ _ fun b hb ↦ ⟨fun _ ↦ trivial, fun _ ↦ hg hb⟩

variable {R : Type*} [CommSemiring R]

/-- A product over the coordinates of functions with finite support is nonzero at finitely many
points. -/
theorem finite_support_prod {ι : Type*} [Fintype ι] {X : ι → Type*} {f : (i : ι) → X i → R}
    (h : ∀ i, (support (f i)).Finite) :
    (support fun x : (i : ι) → X i ↦ ∏ i, f i (x i)).Finite :=
  (Set.Finite.pi fun i ↦ h i).subset fun _ hx i _ hi ↦
    hx (Finset.prod_eq_zero (Finset.mem_univ i) hi)

/-- **The product of finitely many finite-support sums** is the finite-support sum over the
choices of one term in each. -/
theorem prod_finsum {ι : Type*} [Fintype ι] {X : ι → Type*} {f : (i : ι) → X i → R}
    (h : ∀ i, (support (f i)).Finite) :
    ∏ i, ∑ᶠ x, f i x = ∑ᶠ x : (i : ι) → X i, ∏ i, f i (x i) := by
  classical
  simp_rw [finsum_eq_sum _ (h _), Finset.prod_univ_sum]
  refine (finsum_eq_sum_of_support_subset _ fun x hx ↦ ?_).symm
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Set.Finite.mem_toFinset]
  exact fun i hi ↦ hx (Finset.prod_eq_zero (Finset.mem_univ i) hi)

/-- The product of two finite-support sums as one sum over pairs. -/
theorem finsum_mul_finsum {f : α → R} {g : β → R} (hf : (support f).Finite)
    (hg : (support g).Finite) :
    (∑ᶠ a, f a) * ∑ᶠ b, g b = ∑ᶠ p : α × β, f p.1 * g p.2 := by
  rw [finsum_curry _ ((hf.prod hg).subset fun p hp ↦
    ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩), finsum_mul' _ _ hf]
  exact finsum_congr fun a ↦ mul_finsum' _ _ hg

end Finsum

/-! ### Row-finite matrices and their products -/

section Matrix

variable {l m n k R : Type*} [CommSemiring R]

/-- Every row of the matrix has finitely many nonzero entries. A matrix is column finite when its
transpose is row finite. -/
def RowFinite (M : Matrix m n R) : Prop :=
  ∀ i, (support (M i)).Finite

theorem RowFinite.of_finite [Finite n] (M : Matrix m n R) : RowFinite M :=
  fun _ ↦ Set.toFinite _

theorem RowFinite.diagonal [DecidableEq n] (d : n → R) : RowFinite (Matrix.diagonal d) :=
  fun i ↦ (Set.finite_singleton i).subset fun j hj ↦ by
    by_contra h
    exact hj (Matrix.diagonal_apply_ne _ fun hij ↦ h (by simp [hij]))

theorem RowFinite.one [DecidableEq n] : RowFinite (1 : Matrix n n R) := by
  rw [← Matrix.diagonal_one]
  exact .diagonal _

/-- The product of two matrices whose inner index set may be infinite. The sum runs over the
finitely many contributing inner indices, and is `0` if there are infinitely many. -/
noncomputable def finMul (M : Matrix l m R) (N : Matrix m n R) : Matrix l n R :=
  fun i j ↦ ∑ᶠ x, M i x * N x j

theorem finMul_eq_mul [Fintype m] (M : Matrix l m R) (N : Matrix m n R) :
    finMul M N = M * N := by
  ext i j
  rw [finMul, finsum_eq_sum_of_fintype, Matrix.mul_apply]

theorem RowFinite.finMul {M : Matrix l m R} {N : Matrix m n R} (hM : RowFinite M)
    (hN : RowFinite N) : RowFinite (finMul M N) := fun i ↦
  ((hM i).biUnion fun x _ ↦ hN x).subset fun j hj ↦ by
    obtain ⟨x, hx⟩ : ∃ x, M i x * N x j ≠ 0 := by
      by_contra! h
      exact hj (by rw [LGT.finMul, finsum_congr h, finsum_zero])
    exact Set.mem_biUnion (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)

/-- The product of diagonal matrices is diagonal. -/
theorem finMul_diagonal [DecidableEq n] (c d : n → R) :
    finMul (Matrix.diagonal c) (Matrix.diagonal d) = Matrix.diagonal fun x ↦ c x * d x := by
  ext i j
  rw [finMul, finsum_eq_single _ i fun x hx ↦ by rw [Matrix.diagonal_apply_ne' _ hx, zero_mul],
    Matrix.diagonal_apply_eq]
  by_cases h : i = j
  · subst h
    simp
  · simp [Matrix.diagonal_apply_ne _ h]

/-- A row-finite matrix acting on a family of functions: the action of a product is the
composition of the actions. -/
theorem finsum_finMul_mul [NoZeroDivisors R] {M : Matrix l m R} {N : Matrix m n R}
    (hM : RowFinite M) (hN : RowFinite N) (i : l) (f : n → R) :
    ∑ᶠ j, finMul M N i j * f j = ∑ᶠ x, M i x * ∑ᶠ j, N x j * f j := by
  simp_rw [finMul, finsum_mul, mul_finsum, ← mul_assoc]
  refine finsum_comm_of_finite _ (((finite_pairs (hM i) fun x _ ↦ hN x).preimage
    (Equiv.prodComm n m).injective.injOn).subset fun p hp ↦ ?_)
  have := left_ne_zero_of_mul hp
  exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩

/-- The product `X B Y` summed over the pairs of indices of `B`. When `B` has finitely many
nonzero entries it is a finite sum, for arbitrary `X` and `Y`. -/
noncomputable def sandwich (X : Matrix l m R) (B : Matrix m n R) (Y : Matrix n k R) :
    Matrix l k R :=
  fun i j ↦ ∑ᶠ p : m × n, X i p.1 * B p.1 p.2 * Y p.2 j

theorem sandwich_eq_mul [Fintype m] [Fintype n] (X : Matrix l m R) (B : Matrix m n R)
    (Y : Matrix n k R) : sandwich X B Y = X * B * Y := by
  ext i j
  rw [sandwich, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

variable {B : Matrix m n R}

/-- `X (B Y) = X B Y`, for `B` with finitely many nonzero entries. -/
theorem finMul_finMul_eq_sandwich [NoZeroDivisors R] (X : Matrix l m R)
    (hB : {p : m × n | B p.1 p.2 ≠ 0}.Finite) (Y : Matrix n k R) :
    finMul X (finMul B Y) = sandwich X B Y := by
  ext i j
  rw [sandwich, finsum_curry _ (hB.subset fun p hp ↦
    right_ne_zero_of_mul (left_ne_zero_of_mul hp))]
  simp_rw [finMul, mul_finsum, mul_assoc]

theorem sandwich_one [DecidableEq m] [DecidableEq n] : sandwich 1 B 1 = B := by
  ext i j
  rw [sandwich, finsum_eq_single _ (i, j)]
  · simp
  · rintro ⟨x, y⟩ hxy
    by_cases hx : i = x
    · subst hx
      have hy : y ≠ j := fun h ↦ hxy (by rw [h])
      simp [Matrix.one_apply_ne hy]
    · simp [Matrix.one_apply_ne hx]

/-- **Associativity for five factors**: `Y (X B X') Y' = (Y X) B (X' Y')`, when `B` has finitely
many nonzero entries, `X` is column finite and `X'` is row finite. -/
theorem sandwich_sandwich [NoZeroDivisors R] {l' k' : Type*} (Y : Matrix l' l R)
    {X : Matrix l m R} (hX : RowFinite X.transpose)
    (hB : {p : m × n | B p.1 p.2 ≠ 0}.Finite) {X' : Matrix n k R} (hX' : RowFinite X')
    (Y' : Matrix k k' R) :
    sandwich Y (sandwich X B X') Y' = sandwich (finMul Y X) B (finMul X' Y') := by
  ext i j
  have h1 : ∀ q : l × k, Y i q.1 * sandwich X B X' q.1 q.2 * Y' q.2 j =
      ∑ᶠ p : m × n, Y i q.1 * (X q.1 p.1 * B p.1 p.2 * X' p.2 q.2) * Y' q.2 j := fun q ↦ by
    rw [sandwich, mul_finsum, finsum_mul]
  have h2 : ∀ p : m × n, finMul Y X i p.1 * B p.1 p.2 * finMul X' Y' p.2 j =
      ∑ᶠ q : l × k, Y i q.1 * (X q.1 p.1 * B p.1 p.2 * X' p.2 q.2) * Y' q.2 j := fun p ↦ by
    rw [mul_right_comm, finMul, finMul, finsum_mul_finsum (f := fun x ↦ Y i x * X x p.1)
      ((hX p.1).subset fun x hx ↦ right_ne_zero_of_mul hx)
      ((hX' p.2).subset fun x hx ↦ left_ne_zero_of_mul hx), finsum_mul]
    exact finsum_congr fun q ↦ by ring
  rw [sandwich, sandwich, finsum_congr h1, finsum_congr h2]
  refine finsum_comm_of_finite _ (((finite_pairs hB fun p _ ↦ (hX p.1).prod (hX' p.2)).preimage
    (Equiv.prodComm (l × k) (m × n)).injective.injOn).subset fun p hp ↦ ?_)
  have h := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h),
    left_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

end Matrix

end LGT

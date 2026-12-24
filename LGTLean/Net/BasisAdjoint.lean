/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner
import LGTLean.Net.TensorSites

/-!
# Adjoint operators in an orthonormal basis

Let `b` be a basis of a complex vector space `M` and `⟨u, v⟩ = ManyBody.basisInner b u v` the inner
product in which it is orthonormal. `M` is the space of finite combinations of the basis vectors,
which is not complete when `b` is infinite, so that an operator need not have an adjoint. The
relation `ManyBody.IsAdjoint b A A'` says that `A'` is the adjoint of `A`:
`⟨A u, v⟩ = ⟨u, A' v⟩`. Unbounded operators such as the electric energy are included.

The relation is stable under sums, products and scalar multiples, and passes to tensor products:
an operator acting on one factor of a product basis has as adjoint the adjoint on that factor.

This file mentions no gauge theory and belongs in QICLean. It moves there with
`ManyBody.basisInner` (`LGTLean/Net/BasisInner.lean`).

## Main definitions

* `ManyBody.IsAdjoint` — `A'` is the adjoint of `A`.
* `ManyBody.basisUnitary` — the invertible operators whose inverse is the adjoint.

## Main results

* `ManyBody.star_basisInner` — the inner product is Hermitian.
* `ManyBody.isAdjoint_iff_repr` — the adjoint relation by matrix elements.
* `ManyBody.re_basisInner_le_of_diagonal` — the expectation of a diagonal operator.
* `ManyBody.IsAdjoint.rTensor`, `ManyBody.IsAdjoint.lTensor`, `ManyBody.IsAdjoint.siteEnd` —
  adjoints on tensor products.
-/

open scoped TensorProduct ComplexOrder

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The inner product with a basis vector on the left is the coordinate. -/
theorem basisInner_basis_left (b : Module.Basis κ ℂ M) (i : κ) (v : M) :
    basisInner b (b i) v = b.repr v i := by
  rw [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp), star_one, one_mul]

/-- **The inner product is Hermitian.** -/
theorem star_basisInner (b : Module.Basis κ ℂ M) (u v : M) :
    star (basisInner b u v) = basisInner b v u := by
  classical
  rw [basisInner_eq_sum b (s := (b.repr u).support ∪ (b.repr v).support)
      Finset.subset_union_left,
    basisInner_eq_sum b (s := (b.repr u).support ∪ (b.repr v).support)
      Finset.subset_union_right, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul', star_star, mul_comm]

/-- The square of the norm is real. -/
theorem ofReal_re_basisInner_self (b : Module.Basis κ ℂ M) (u : M) :
    ((basisInner b u u).re : ℂ) = basisInner b u u :=
  Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.1 (basisInner_self_nonneg b u)).2)

theorem re_basisInner_self_nonneg (b : Module.Basis κ ℂ M) (u : M) :
    0 ≤ (basisInner b u u).re :=
  (Complex.nonneg_iff.1 (basisInner_self_nonneg b u)).1

/-- **`A'` is the adjoint of `A`** for the inner product in which the basis `b` is orthonormal:
`⟨A u, v⟩ = ⟨u, A' v⟩` for all `u`, `v`. -/
def IsAdjoint (b : Module.Basis κ ℂ M) (A A' : Module.End ℂ M) : Prop :=
  ∀ u v, basisInner b (A u) v = basisInner b u (A' v)

variable {b : Module.Basis κ ℂ M} {A A' B B' : Module.End ℂ M}

namespace IsAdjoint

theorem symm (h : IsAdjoint b A A') : IsAdjoint b A' A := fun u v ↦ by
  rw [← star_basisInner, ← h, star_basisInner]

theorem one : IsAdjoint b (1 : Module.End ℂ M) 1 := fun _ _ ↦ rfl

theorem zero : IsAdjoint b (0 : Module.End ℂ M) 0 := fun u v ↦ by simp

theorem add (hA : IsAdjoint b A A') (hB : IsAdjoint b B B') : IsAdjoint b (A + B) (A' + B') :=
  fun u v ↦ by
    simp only [LinearMap.add_apply, map_add, hA u v, hB u v]

theorem smul (c : ℂ) (hA : IsAdjoint b A A') : IsAdjoint b (c • A) (star c • A') := fun u v ↦ by
  simp [hA u v]

theorem mul (hA : IsAdjoint b A A') (hB : IsAdjoint b B B') : IsAdjoint b (A * B) (B' * A') :=
  fun u v ↦ by rw [Module.End.mul_apply, Module.End.mul_apply, hA, hB]

theorem sum {ι : Type*} (s : Finset ι) {A A' : ι → Module.End ℂ M}
    (h : ∀ i ∈ s, IsAdjoint b (A i) (A' i)) : IsAdjoint b (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The adjoint is unique. -/
theorem unique {A'' : Module.End ℂ M} (h : IsAdjoint b A A') (h' : IsAdjoint b A A'') :
    A' = A'' := by
  refine LinearMap.ext fun v ↦ b.repr.injective (Finsupp.ext fun x ↦ ?_)
  rw [← basisInner_basis_left, ← basisInner_basis_left, ← h, ← h']

end IsAdjoint

/-- **The adjoint relation by matrix elements**: the matrix of `A'` is the conjugate transpose of
the matrix of `A`. -/
theorem isAdjoint_iff_repr :
    IsAdjoint b A A' ↔ ∀ i j, star (b.repr (A (b i)) j) = b.repr (A' (b j)) i := by
  constructor
  · intro h i j
    have := h (b i) (b j)
    rwa [← star_basisInner, basisInner_basis_left, basisInner_basis_left] at this
  · intro h u v
    have key : (basisInner b).comp A = (LinearMap.lcomp ℂ ℂ A').comp (basisInner b) := by
      refine b.ext fun i ↦ b.ext fun j ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lcomp_apply,
        ← star_basisInner, basisInner_basis_left, basisInner_basis_left, h]
    exact LinearMap.congr_fun (LinearMap.congr_fun key u) v

/-! ### Unitary operators -/

/-- **The unitary operators** for the inner product in which the basis `b` is orthonormal: the
invertible operators whose inverse is the adjoint. -/
def basisUnitary (b : Module.Basis κ ℂ M) : Submonoid (Module.End ℂ M) where
  carrier := {A | ∃ A', IsAdjoint b A A' ∧ A' * A = 1 ∧ A * A' = 1}
  one_mem' := ⟨1, IsAdjoint.one, one_mul 1, one_mul 1⟩
  mul_mem' := by
    rintro A B ⟨A', hA, h1, h2⟩ ⟨B', hB, h3, h4⟩
    refine ⟨B' * A', hA.mul hB, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc A', h1, one_mul, h3]
    · rw [mul_assoc, ← mul_assoc B, h4, one_mul, h2]

/-- An invertible operator is unitary if and only if its inverse is its adjoint. -/
theorem coe_mem_basisUnitary {b : Module.Basis κ ℂ M} {u : (Module.End ℂ M)ˣ} :
    (u : Module.End ℂ M) ∈ basisUnitary b ↔
      IsAdjoint b (u : Module.End ℂ M) (u⁻¹ : (Module.End ℂ M)ˣ) := by
  constructor
  · rintro ⟨A', h, -, h2⟩
    rwa [← Units.eq_inv_of_mul_eq_one_left h2]
  · exact fun h ↦ ⟨_, h, u.inv_mul, u.mul_inv⟩

/-! ### Diagonal operators -/

/-- The coordinates of `A y` for an operator diagonal in the basis. -/
theorem repr_of_diagonal {a : κ → ℂ} (h : ∀ x, A (b x) = a x • b x) (y : M) (x : κ) :
    b.repr (A y) x = a x * b.repr y x := by
  classical
  have hL : Finsupp.lapply x ∘ₗ b.repr.toLinearMap ∘ₗ A =
      a x • (Finsupp.lapply x ∘ₗ b.repr.toLinearMap) := by
    refine b.ext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, h, map_smul,
      b.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hx : i = x <;> simp [hx]
  exact LinearMap.congr_fun hL y

/-- The square of the norm is the sum of the squares of the coordinates. -/
theorem re_basisInner_self (y : M) :
    (basisInner b y y).re = ∑ x ∈ (b.repr y).support, ‖b.repr y x‖ ^ 2 := by
  rw [basisInner_eq_sum b subset_rfl, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The expectation of a real diagonal operator is at most `c ‖y‖²` if its diagonal is at most `c`
on the coordinates of `y`. -/
theorem re_basisInner_le_of_diagonal {a : κ → ℝ} (h : ∀ x, A (b x) = (a x : ℂ) • b x) {c : ℝ}
    {y : M} (hy : ∀ x, b.repr y x ≠ 0 → a x ≤ c) :
    (basisInner b y (A y)).re ≤ c * (basisInner b y y).re := by
  rw [re_basisInner_self, basisInner_eq_sum b subset_rfl, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have : star (b.repr y x) * b.repr (A y) x = ((a x * ‖b.repr y x‖ ^ 2 : ℝ) : ℂ) := by
    rw [repr_of_diagonal h, Complex.star_def]
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [this, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hy x (Finsupp.mem_support_iff.1 hx)) (by positivity)

/-! ### Tensor products -/

section Tensor

variable {κ' N : Type*} [AddCommGroup N] [Module ℂ N] {b' : Module.Basis κ' ℂ N}

/-- The adjoint of an operator on the left factor of a tensor product. -/
theorem IsAdjoint.rTensor (h : IsAdjoint b A A') :
    IsAdjoint (b.tensorProduct b') (A.rTensor N) (A'.rTensor N) := by
  classical
  rw [isAdjoint_iff_repr] at h ⊢
  rintro ⟨i, i'⟩ ⟨j, j'⟩
  simp only [Module.Basis.tensorProduct_apply', LinearMap.rTensor_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self, smul_eq_mul, star_mul', h,
    Finsupp.single_apply]
  by_cases hij : i' = j' <;> simp [hij, Ne.symm]

/-- The adjoint of an operator on the right factor of a tensor product. -/
theorem IsAdjoint.lTensor {A A' : Module.End ℂ N} (h : IsAdjoint b' A A') :
    IsAdjoint (b.tensorProduct b') (A.lTensor M) (A'.lTensor M) := by
  classical
  rw [isAdjoint_iff_repr] at h ⊢
  rintro ⟨i, i'⟩ ⟨j, j'⟩
  simp only [Module.Basis.tensorProduct_apply', LinearMap.lTensor_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self, smul_eq_mul, star_mul', h,
    Finsupp.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- The adjoint of an operator on one factor of a product over sites. -/
theorem IsAdjoint.siteEnd {S : Type*} [DecidableEq S] [Finite S] {M : S → Type*}
    [∀ s, AddCommGroup (M s)] [∀ s, Module ℂ (M s)] {κ : S → Type*}
    {b : ∀ s, Module.Basis (κ s) ℂ (M s)} {s : S} {A A' : Module.End ℂ (M s)}
    (h : IsAdjoint (b s) A A') :
    IsAdjoint (Basis.piTensorProduct b) (siteEnd s A) (siteEnd s A') := by
  classical
  cases nonempty_fintype S
  rw [isAdjoint_iff_repr] at h ⊢
  intro i j
  rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply, siteEnd_tprod, siteEnd_tprod,
    Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply, star_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  by_cases ht : t = s
  · subst ht
    simp [h]
  · simp only [Function.update_of_ne ht, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i t = j t <;> simp [hij, eq_comm]

end Tensor

end ManyBody

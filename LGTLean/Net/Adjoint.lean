/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner

/-!
# Adjoint operators

Two operators `A`, `B` on a complex vector space with a basis `b` are adjoint to each other when
`⟨A u, v⟩ = ⟨u, B v⟩` for the inner product `ManyBody.basisInner b`, in which `b` is orthonormal.
On finitely supported wave functions an operator need not have an adjoint, so this is a relation.

This file mentions no gauge theory and moves to QICLean together with
`LGTLean/Net/BasisInner.lean`.

## Main definitions

* `ManyBody.IsAdjoint` — two operators adjoint to each other for `ManyBody.basisInner b`.

## Main results

* `ManyBody.isAdjoint_iff` — adjoint operators are those with conjugate transposed matrices.
-/

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

variable (b) in
/-- The operator `B` is **adjoint** to `A` for the inner product in which `b` is orthonormal. -/
def IsAdjoint (A B : Module.End ℂ M) : Prop :=
  ∀ x y, basisInner b (A x) y = basisInner b x (B y)

theorem star_basisInner (x y : M) : star (basisInner b x y) = basisInner b y x := by
  classical
  rw [basisInner_eq_sum b (Finset.subset_union_left (s₂ := (b.repr y).support)),
    basisInner_eq_sum b (Finset.subset_union_right (s₁ := (b.repr x).support)), star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul', star_star, mul_comm]

theorem basisInner_basis_left (k : κ) (y : M) : basisInner b (b k) y = b.repr y k := by
  rw [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp)]
  simp

/-- `⟨x, b_k⟩` is the conjugate of the coefficient of `x` at `k`. -/
theorem basisInner_basis_right (x : M) (k : κ) : basisInner b x (b k) = star (b.repr x k) := by
  rw [← star_basisInner, basisInner_basis_left]

/-- Two operators are adjoint exactly when their matrices are conjugate transposes. -/
theorem isAdjoint_iff {A B : Module.End ℂ M} :
    IsAdjoint b A B ↔ ∀ k l, star (b.repr (A (b k)) l) = b.repr (B (b l)) k := by
  constructor
  · intro h k l
    rw [← basisInner_basis_left, star_basisInner, h, basisInner_basis_left]
  · intro h u v
    have h1 : (basisInner b).comp A = (basisInner b).compl₂ B := by
      refine b.ext fun k ↦ b.ext fun l ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]
      rw [basisInner_basis_left, ← h, ← star_basisInner, basisInner_basis_left]
    exact LinearMap.congr_fun (LinearMap.congr_fun h1 u) v

namespace IsAdjoint

variable {A B A' B' : Module.End ℂ M}

theorem symm (h : IsAdjoint b A B) : IsAdjoint b B A := fun x y ↦ by
  rw [← star_basisInner, ← h, star_basisInner]

theorem one : IsAdjoint b (1 : Module.End ℂ M) 1 := fun _ _ ↦ rfl

theorem zero : IsAdjoint b (0 : Module.End ℂ M) 0 := fun x y ↦ by simp

theorem add (h : IsAdjoint b A B) (h' : IsAdjoint b A' B') : IsAdjoint b (A + A') (B + B') :=
  fun x y ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, h, h']

theorem smul (h : IsAdjoint b A B) (c : ℂ) : IsAdjoint b (c • A) (star c • B) := fun x y ↦ by
  simp only [LinearMap.smul_apply, map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, h x y]

theorem mul (h : IsAdjoint b A B) (h' : IsAdjoint b A' B') : IsAdjoint b (A * A') (B' * B) :=
  fun x y ↦ by
    rw [mul_apply_eq_comp, h, h', ← mul_apply_eq_comp]

theorem sum {ι : Type*} (s : Finset ι) {A B : ι → Module.End ℂ M}
    (h : ∀ i ∈ s, IsAdjoint b (A i) (B i)) : IsAdjoint b (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- An operator plus its adjoint is symmetric. -/
theorem add_self (h : IsAdjoint b A B) (x y : M) :
    basisInner b ((A + B) x) y = basisInner b x ((A + B) y) := by
  have := h.add h.symm x y
  rwa [add_comm B A] at this

end IsAdjoint

end ManyBody

end

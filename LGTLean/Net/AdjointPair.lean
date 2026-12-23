/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner

/-!
# Adjoint pairs of operators

Two operators `A`, `A'` on a complex vector space with a basis `b` are adjoint to each other when
`⟨A u, v⟩ = ⟨u, A' v⟩` for the inner product `ManyBody.basisInner b`, in which `b` is orthonormal.
On finitely supported wave functions an operator need not have an adjoint, so this is a relation.

This file mentions no gauge theory and moves to QICLean together with
`LGTLean/Net/BasisInner.lean`.

## Main definitions

* `ManyBody.IsAdjointPair` — two operators adjoint to each other for `ManyBody.basisInner b`.

## Main results

* `ManyBody.isAdjointPair_iff` — adjoint pairs are those with conjugate transposed matrices.
-/

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Two operators adjoint to each other for the inner product with orthonormal basis `b`. -/
def IsAdjointPair (b : Module.Basis κ ℂ M) (A A' : Module.End ℂ M) : Prop :=
  ∀ u v, basisInner b (A u) v = basisInner b u (A' v)

variable {b : Module.Basis κ ℂ M} {A A' B B' : Module.End ℂ M}

theorem star_basisInner (u v : M) : star (basisInner b u v) = basisInner b v u := by
  classical
  rw [basisInner_eq_sum b (Finset.subset_union_left (s₂ := (b.repr v).support)),
    basisInner_eq_sum b (Finset.subset_union_right (s₁ := (b.repr u).support)), star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul', star_star, mul_comm]

theorem basisInner_basis_left (k : κ) (v : M) : basisInner b (b k) v = b.repr v k := by
  rw [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp)]
  simp

/-- Two operators are adjoint exactly when their matrices are conjugate transposes. -/
theorem isAdjointPair_iff :
    IsAdjointPair b A A' ↔ ∀ k l, star (b.repr (A (b k)) l) = b.repr (A' (b l)) k := by
  constructor
  · intro h k l
    rw [← basisInner_basis_left, star_basisInner, h, basisInner_basis_left]
  · intro h u v
    have h1 : (basisInner b).comp A = (basisInner b).compl₂ A' := by
      refine b.ext fun k ↦ b.ext fun l ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]
      rw [basisInner_basis_left, ← h, ← star_basisInner, basisInner_basis_left]
    exact LinearMap.congr_fun (LinearMap.congr_fun h1 u) v

namespace IsAdjointPair

theorem mul (hA : IsAdjointPair b A A') (hB : IsAdjointPair b B B') :
    IsAdjointPair b (A * B) (B' * A') := fun u v ↦ by
  rw [Module.End.mul_apply, Module.End.mul_apply, hA, hB]

theorem symm (hA : IsAdjointPair b A A') : IsAdjointPair b A' A := fun u v ↦ by
  rw [← star_basisInner, ← hA, star_basisInner]

theorem one : IsAdjointPair b (1 : Module.End ℂ M) 1 := fun _ _ ↦ rfl

theorem zero : IsAdjointPair b (0 : Module.End ℂ M) 0 := fun u v ↦ by simp

theorem sum {ι : Type*} (s : Finset ι) {A A' : ι → Module.End ℂ M}
    (h : ∀ i ∈ s, IsAdjointPair b (A i) (A' i)) :
    IsAdjointPair b (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := fun u v ↦ by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi u v

end IsAdjointPair

end ManyBody

end

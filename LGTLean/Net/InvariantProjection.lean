/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint

/-!
# The orthogonal projection onto a subspace of an algebraic state space

Let a complex vector space `M`, not complete, have the inner product in which a basis `b` is
orthonormal. A subspace `L` need not have an orthogonal complement in `M`. If every vector has a
nearest one in `L`, the orthogonal projection onto `L` is an operator on `M`, equal to its adjoint,
and it commutes with every symmetric operator that preserves `L`
(`ManyBody.exists_projection`). The use is `L` the space of invariant vectors of a group that acts
by operators preserving finite-dimensional subspaces that exhaust `M`.

This file mentions no gauge theory and belongs in QICLean.
-/

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- **The orthogonal projection onto a subspace `L`** for which every vector `x` has a vector
`l ∈ L` with `x - l` orthogonal to `L`. It commutes with the symmetric operators that preserve
`L`. -/
theorem exists_projection {L : Submodule ℂ M}
    (hL : ∀ x, ∃ l ∈ L, ∀ l' ∈ L, basisInner b l' (x - l) = 0) :
    ∃ P : Module.End ℂ M, IsAdjoint b P P ∧ P * P = P ∧ LinearMap.range P = L ∧
      (∀ x ∈ L, P x = x) ∧
      ∀ A : Module.End ℂ M, IsAdjoint b A A → (∀ x ∈ L, A x ∈ L) → Commute P A := by
  choose f hf h using hL
  -- The nearest vector is unique.
  have huniq : ∀ x l, l ∈ L → (∀ l' ∈ L, basisInner b l' (x - l) = 0) → f x = l := by
    intro x l hl hl'
    refine sub_eq_zero.1 ((basisInner_self_eq_zero_iff b).1 ?_)
    have h1 : f x - l = (x - l) - (x - f x) := by abel
    conv_lhs => arg 2; rw [h1]
    rw [map_sub, hl' _ (L.sub_mem (hf x) hl), h x _ (L.sub_mem (hf x) hl), sub_zero]
  let P : Module.End ℂ M :=
    { toFun := f
      map_add' := fun x y ↦ huniq _ _ (L.add_mem (hf x) (hf y)) fun l' hl' ↦ by
        rw [add_sub_add_comm, map_add, h x l' hl', h y l' hl', add_zero]
      map_smul' := fun c x ↦ huniq _ _ (L.smul_mem c (hf x)) fun l' hl' ↦ by
        rw [RingHom.id_apply, ← smul_sub, map_smul, h x l' hl', smul_zero] }
  have hP : ∀ x, P x = f x := fun _ ↦ rfl
  have hfix : ∀ x ∈ L, P x = x := fun x hx ↦ huniq _ _ hx fun l' _ ↦ by rw [sub_self, map_zero]
  have hinner : ∀ l ∈ L, ∀ x, basisInner b l (P x) = basisInner b l x := fun l hl x ↦ by
    have h1 := h x l hl
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm
  refine ⟨P, fun x y ↦ ?_, LinearMap.ext fun x ↦ hfix _ (hf x), ?_, hfix, fun A hA hAL ↦ ?_⟩
  · change basisInner b (f x) y = basisInner b x (f y)
    have hinner' : ∀ l ∈ L, ∀ x, basisInner b l (f x) = basisInner b l x := hinner
    rw [← star_basisInner (f y) x, ← hinner' _ (hf y) x, star_basisInner, hinner' _ (hf x)]
  · refine le_antisymm ?_ fun x hx ↦ ⟨x, hfix x hx⟩
    rintro _ ⟨x, rfl⟩
    exact hf x
  · refine LinearMap.ext fun x ↦ huniq _ _ (hAL _ (hf x)) fun l' hl' ↦ ?_
    change basisInner b l' (A x - A (f x)) = 0
    rw [← A.map_sub, ← hA, h x _ (hAL _ hl')]

end ManyBody

end

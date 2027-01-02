/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.ConditionalSupport

/-!
# A product overlap estimate by applying symmetries on one side

A target state is invariant under several permutations of basis
states. If applying each permutation and replacing the second part
by a fixed string can land in the support at most once, any product
state pays the inverse of the number of permutations in fidelity.

This belongs with the finite bipartite estimates in QICLean.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {T J A B : Type*} [Fintype T] [Fintype J] [Fintype A] [Fintype B]
  {x y : T → ℂ}

theorem sum_norm_sq (w : EuclideanSpace ℂ T) : normSqSum w.ofLp = ‖w‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← normSqSum_eq, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K]
  simp

omit [Fintype A] [Fintype B] in
variable [Finite A] [Finite B] in
theorem orbit_fidelity (e : T ≃ A × B) (σ : J → Equiv.Perm T) (P : T → Prop)
    {u v : EuclideanSpace ℂ T}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hs : ∀ t, u t ≠ 0 → P t)
    (hi : ∀ j t, u (σ j t) = u t)
    (ho : ∀ t b i j, P (e.symm ((e (σ i t)).1, b)) → P (e.symm ((e (σ j t)).1, b)) → i = j)
    (f : A → ℂ) (g : B → ℂ) (hf : ∀ t, v t = f (e t).1 * g (e t).2) :
    (Fintype.card J : ℝ) * ‖⟪v, u⟫_ℂ‖ ^ 2 ≤ 1 := by
  classical
  have h := support_bound (x := u.ofLp) e f g hf (fun a b ↦ P (e.symm (a, b)))
    (fun t ht ↦ by simpa using hs t ht) (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    (fun b ↦ orbit_bound σ hi _ (fun t ↦ ho t b))
  rw [sum_norm_sq, sum_norm_sq, hu, hv, one_pow, mul_one] at h
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact h

end ManyBody.Crossing

end

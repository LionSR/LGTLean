/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.ConditionalSupport

/-!
# Overlap of an invariant state with product states

Let `T ≃ A × B` be the basis of a bipartite space and `u` a unit vector invariant under
permutations `σ j`, `j ∈ J`, of the basis, with support in an event `P`. Suppose that, after
applying `σ j` to a basis element and replacing its second component by a fixed `b`, the result
lies in `P` for at most one `j`. Then every unit product vector `v = f ⊗ g` satisfies

    |J| |⟨v, u⟩|² ≤ 1.

An example is the superposition of all solutions of a system of local constraints with its group
of symmetries: the component in `A` of a solution then takes many equally likely values, of which
a given component in `B` allows few.

The event that the first component is compatible with `b` has weight at most `1/|J|` by
`ManyBody.Crossing.orbit_bound`, and `ManyBody.Crossing.support_bound` gives the overlap.

## Main results

* `ManyBody.Crossing.orbit_fidelity`.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {T J A B : Type*} [Fintype T] [Fintype J] [Fintype A] [Fintype B]
  {x y : T → ℂ}

/-- For a vector of Euclidean space, the sum of the squared absolute values of the coordinates is
the squared norm. -/
theorem sum_norm_sq (w : EuclideanSpace ℂ T) : normSqSum w.ofLp = ‖w‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← normSqSum_eq, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K]
  simp

omit [Fintype A] [Fintype B] in
variable [Finite A] [Finite B] in
/-- Let `u`, `v` be unit vectors on `T ≃ A × B`, with `v` a product `f ⊗ g`. Let `u` be supported
in `P` and invariant under the permutations `σ j`, and suppose that for all `t` and `b` at most
one `j` satisfies `P` at the pair of the first component of `σ j t` and `b`. Then
`|J| |⟨v, u⟩|² ≤ 1`. -/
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

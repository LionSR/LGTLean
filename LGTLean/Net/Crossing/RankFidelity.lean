/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.RankExpansion

/-!
# The rank cost of one-sided symmetries

Each power of Schmidt rank recovers at most the same factor of
squared overlap, uniformly over the shape and sizes of the two sides.

This belongs with the finite bipartite estimates in QICLean.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {T J A B : Type*} [Fintype T] [Fintype J] [Fintype A] [Fintype B]
  {x y : T → ℂ}

theorem rank_bound (e : T ≃ A × B) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ (f : A → ℂ) (g : B → ℂ),
      r * ‖star (fun t ↦ f (e t).1 * g (e t).2) ⬝ᵥ x‖ ^ 2 ≤ normSqSum f * normSqSum g) :
    r * ‖star y ⬝ᵥ x‖ ^ 2 ≤ (schmidtRank (y ∘ e.symm) : ℝ) * normSqSum y := by
  obtain ⟨k, f, g, hk, he, hn, hs⟩ := rank_expansion e y
  let z := fun i ↦ star (fun t ↦ f i (e t).1 * g i (e t).2) ⬝ᵥ x
  have hz : star y ⬝ᵥ x = star (fun _ : Fin k ↦ (1 : ℂ)) ⬝ᵥ z := by
    simp only [dotProduct, Pi.star_apply, he, star_sum, star_one, one_mul, sum_mul, z]
    rw [sum_comm]
  rw [hz, ← hk]
  refine (mul_le_mul_of_nonneg_left (norm_dot_sq_le _ _) hr).trans ?_
  rw [mul_left_comm, show normSqSum (fun _ : Fin k ↦ (1 : ℂ)) = k by simp [normSqSum], ← hs]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [normSqSum, mul_sum]
  exact sum_le_sum fun i _ ↦ (hp (f i) (g i)).trans_eq (by rw [hn, one_mul])

omit [Fintype A] [Fintype B] in
variable [Finite A] [Finite B] in
theorem orbit_rank (e : T ≃ A × B) (σ : J → Equiv.Perm T) (P : T → Prop)
    {u v : EuclideanSpace ℂ T}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hs : ∀ t, u t ≠ 0 → P t)
    (hi : ∀ j t, u (σ j t) = u t)
    (ho : ∀ t b i j, P (e.symm ((e (σ i t)).1, b)) → P (e.symm ((e (σ j t)).1, b)) → i = j) :
    (Fintype.card J : ℝ) * ‖⟪v, u⟫_ℂ‖ ^ 2 ≤ schmidtRank (v.ofLp ∘ e.symm) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  refine (rank_bound e (Nat.cast_nonneg _) ?_).trans_eq (by rw [sum_norm_sq, hv, one_pow, mul_one])
  intro f g
  have h := support_bound (x := u.ofLp) (y := fun t ↦ f (e t).1 * g (e t).2)
    e f g (fun _ ↦ rfl) (fun a b ↦ P (e.symm (a, b)))
    (fun t ht ↦ by simpa using hs t ht) (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    (fun b ↦ orbit_bound σ hi _ (fun t ↦ ho t b))
  refine h.trans_eq ?_
  rw [sum_norm_sq, hu, one_pow, mul_one]
  exact normSqSum_factor e f g fun _ ↦ rfl

end ManyBody.Crossing

end

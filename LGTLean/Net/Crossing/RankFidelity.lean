/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.RankExpansion

/-!
# Overlap of an invariant state with states of small Schmidt rank

Let `T ≃ A × B` be the basis of a bipartite space. If `r ≥ 0` and a vector `x` satisfies
`r |⟨f ⊗ g, x⟩|² ≤ ‖f‖² ‖g‖²` for all product vectors, then every `y` satisfies

    r |⟨y, x⟩|² ≤ (Schmidt rank of y) ‖y‖².

One writes `y` as a sum of as many products as its rank (`ManyBody.Crossing.rank_expansion`) and
applies the Cauchy–Schwarz inequality to the sum.

Now let `u` be a unit vector supported in an event `P` and invariant under permutations `σ j`,
`j ∈ J`, such that for each basis element `t` and each `b` at most one `σ j t` has a first
component compatible with `b`. Then `|J| |⟨v, u⟩|²` is at most the Schmidt rank of `v`, for every
unit vector `v`. In particular `u` itself has Schmidt rank at least `|J|`.

## Main results

* `ManyBody.Crossing.rank_bound`: from product vectors to vectors of given rank.
* `ManyBody.Crossing.orbit_rank`: the bound for an invariant state.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {T J A B : Type*} [Fintype T] [Fintype J] [Fintype A] [Fintype B]
  {x y : T → ℂ}

/-- If `0 ≤ r` and `r |⟨f ⊗ g, x⟩|² ≤ ‖f‖² ‖g‖²` for all `f`, `g`, then `r |⟨y, x⟩|²` is at most
the Schmidt rank of `y` times `‖y‖²`. -/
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
/-- Let `u`, `v` be unit vectors on `T ≃ A × B`. Let `u` be supported in `P` and invariant under
the permutations `σ j`, and suppose that for all `t` and `b` at most one `j` satisfies `P` at the
pair of the first component of `σ j t` and `b`. Then `|J| |⟨v, u⟩|²` is at most the Schmidt rank
of `v`. -/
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

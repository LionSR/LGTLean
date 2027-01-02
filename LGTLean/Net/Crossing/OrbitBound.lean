/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms

/-!
# The weight of an event met once by a family of symmetries

Let `x : T → ℂ` be a function on a finite set, invariant under permutations `σ j`, `j ∈ J`, that
need not form a group. Let `P` be an event such that for each `t` at most one of the points
`σ j t` lies in `P`. Then

    |J| ∑ t ∈ P, |x t|² ≤ ∑ t, |x t|²,

since the sets `σ j⁻¹ P` are disjoint and have equal weight. The sum on the right is
`ManyBody.normSqSum x`. The file also proves that this sum is multiplicative for a product
`y t = f a g b`, where `t` corresponds to `(a, b)`.

## Main results

* `ManyBody.Crossing.orbit_bound`, `ManyBody.Crossing.normSqSum_factor`.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {T J A B : Type*} [Fintype T] [Fintype J] [Fintype A] [Fintype B]
  {x y : T → ℂ}

/-- If `x` is invariant under the permutations `σ j` and no point is carried into the event `P` by
two different `σ j`, then `|J| ∑ t ∈ P, |x t|² ≤ ∑ t, |x t|²`. -/
theorem orbit_bound (σ : J → Equiv.Perm T) (hx : ∀ j t, x (σ j t) = x t)
    (P : T → Prop) [DecidablePred P]
    (hu : ∀ t i j, P (σ i t) → P (σ j t) → i = j) :
    (Fintype.card J : ℝ) * (∑ t, if P t then ‖x t‖ ^ 2 else 0) ≤ normSqSum x := by
  classical
  have h (j : J) : (∑ t, if P t then ‖x t‖ ^ 2 else 0) =
      ∑ t, if P (σ j t) then ‖x t‖ ^ 2 else 0 := by
    rw [← Equiv.sum_comp (σ j) (fun t ↦ if P t then ‖x t‖ ^ 2 else 0)]
    simp only [hx]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  conv_lhs => enter [2, j]; rw [h j]
  rw [sum_comm]
  refine sum_le_sum fun t _ ↦ ?_
  by_cases hn : ∃ j, P (σ j t)
  · obtain ⟨j, hj⟩ := hn
    rw [sum_eq_single j]
    · rw [ite_eq_left hj]
    · exact fun i _ hi ↦ ite_eq_right (fun h ↦ hi (hu t i j h hj))
    simp
  simp [not_exists.1 hn]

/-- For `y t = f a * g b` with `t ↔ (a, b)`, the sum of `|y t|²` is the product of the sums for
`f` and for `g`. -/
theorem normSqSum_factor (e : T ≃ A × B) (f : A → ℂ) (g : B → ℂ)
    (hy : ∀ t, y t = f (e t).1 * g (e t).2) :
    normSqSum y = normSqSum f * normSqSum g := by
  unfold normSqSum
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by
    simp only [hy, Equiv.apply_symm_apply, norm_mul, mul_pow, mul_sum]

end ManyBody.Crossing

end

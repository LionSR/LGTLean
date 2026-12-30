/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms

/-!
# A counting-measure bound from invariant amplitudes

No group structure on the index set is needed. If at most one of
the permutations can take any point to an event, the event has
probability at most the reciprocal of their number.

This belongs with the finite bipartite estimates in QICLean.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {T J A B : Type*} [Fintype T] [Fintype J] [Fintype A] [Fintype B]
  {x y : T → ℂ}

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

theorem normSqSum_factor (e : T ≃ A × B) (f : A → ℂ) (g : B → ℂ)
    (hy : ∀ t, y t = f (e t).1 * g (e t).2) :
    normSqSum y = normSqSum f * normSqSum g := by
  unfold normSqSum
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by
    simp only [hy, Equiv.apply_symm_apply, norm_mul, mul_pow, mul_sum]

end ManyBody.Crossing

end

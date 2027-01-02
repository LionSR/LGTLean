/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.OrbitBound

/-!
# Overlap with a product vector from the support of a state

Let `T ≃ A × B` be the basis of a bipartite space and `x : T → ℂ` a vector whose support lies in a
relation `P ⊆ A × B`. Suppose that for some `r ≥ 0` and every `b`

    r ∑ over t = (a, b') with P a b, |x t|² ≤ ‖x‖².

Thus, for the distribution `|x|² / ‖x‖²`, the component in `A` is compatible with any given `b`
with probability at most `1/r`. Then every product vector `y = f ⊗ g` satisfies

    r |⟨y, x⟩|² ≤ ‖y‖² ‖x‖².

Proof: apply the Cauchy–Schwarz inequality in `B` to each row `x(a, ·)`, restricted to the `b`
compatible with `a`, then in `A`, and exchange the sums. Norms are written with
`ManyBody.normSqSum`, the sum of the squared absolute values.

## Main results

* `ManyBody.Crossing.support_bound`.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {T J A B : Type*} [Fintype T] [Fintype J] [Fintype A] [Fintype B]
  {x y : T → ℂ}

private theorem restrict_row (x g : B → ℂ)
    (h : B → Prop) [DecidablePred h] (hs : ∀ b, x b ≠ 0 → h b) :
    ‖star g ⬝ᵥ x‖ ^ 2 ≤ normSqSum x * ∑ b, if h b then ‖g b‖ ^ 2 else 0 := by
  let g' := fun b ↦ if h b then g b else 0
  have he : star g ⬝ᵥ x = star g' ⬝ᵥ x := by
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : x b = 0
    · simp [hb]
    simp [g', hs b hb]
  rw [he, mul_comm]
  refine (norm_dot_sq_le g' x).trans_eq ?_
  congr 1
  exact sum_congr rfl fun b _ ↦ by by_cases hb : h b <;> simp [g', hb]

private theorem conditional_bound (u : A → B → ℂ) (g : B → ℂ)
    (P : A → B → Prop) [∀ a, DecidablePred (P a)] (hs : ∀ a b, u a b ≠ 0 → P a b)
    (r t : ℝ) (hr : 0 ≤ r)
    (hh : ∀ b, r * (∑ a, if P a b then normSqSum (u a) else 0) ≤ t) :
    r * normSqSum (fun a ↦ star g ⬝ᵥ u a) ≤ t * normSqSum g := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ ↦
    restrict_row (u a) g (P a) (hs a))) hr).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [normSqSum, mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  · have h := mul_le_mul_of_nonneg_right (hh b) (sq_nonneg ‖g b‖)
    rw [mul_assoc, sum_mul, mul_sum] at h
    simpa only [ite_mul, zero_mul, mul_ite, mul_zero] using h

omit [Fintype A] [Fintype B] in
variable [Finite A] [Finite B] in
/-- Let `y t = f a * g b` with `t ↔ (a, b)`, let `x` be supported in the relation `P`, and let
`0 ≤ r`. If for every `b` the weight `∑ |x t|²` over the `t` whose first component is compatible
with `b` is at most `‖x‖² / r`, in the form `r * ∑ ≤ ‖x‖²`, then `r |⟨y, x⟩|² ≤ ‖y‖² ‖x‖²`. -/
theorem support_bound (e : T ≃ A × B) (f : A → ℂ) (g : B → ℂ)
    (hy : ∀ t, y t = f (e t).1 * g (e t).2)
    (P : A → B → Prop) [∀ a, DecidablePred (P a)]
    (hs : ∀ t, x t ≠ 0 → P (e t).1 (e t).2) {r : ℝ} (hr : 0 ≤ r)
    (hh : ∀ b, r * (∑ t, if P (e t).1 b then ‖x t‖ ^ 2 else 0) ≤ normSqSum x) :
    r * ‖star y ⬝ᵥ x‖ ^ 2 ≤ normSqSum y * normSqSum x := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let u := fun a b ↦ x (e.symm (a, b))
  have he : star y ⬝ᵥ x = star f ⬝ᵥ (fun a ↦ star g ⬝ᵥ u a) := by
    unfold dotProduct
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [Pi.star_apply, hy, Equiv.apply_symm_apply, star_mul', mul_sum, mul_assoc, u]
  have hc (a b) (h : u a b ≠ 0) : P a b := by
    simpa using hs (e.symm (a, b)) h
  have hd (b : B) : r * (∑ a, if P a b then normSqSum (u a) else 0) ≤ normSqSum x := by
    apply le_trans _ (hh b)
    rw [← Equiv.sum_comp e.symm (fun t ↦ if P (e t).1 b then ‖x t‖ ^ 2 else 0),
      Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    refine le_of_eq (congrArg (r * ·) (sum_congr rfl fun a _ ↦ ?_))
    by_cases h : P a b <;> simp [h, u, normSqSum]
  rw [he, normSqSum_factor e f g hy]
  refine (mul_le_mul_of_nonneg_left (norm_dot_sq_le _ _) hr).trans ?_
  rw [mul_left_comm, mul_assoc, mul_comm (normSqSum g)]
  exact mul_le_mul_of_nonneg_left (conditional_bound u g P hc _ _ hr hd) (normSqSum_nonneg _)

end ManyBody.Crossing

end

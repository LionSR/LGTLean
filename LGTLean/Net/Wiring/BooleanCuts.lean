/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Diagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# From two-colorings to labelings with several values

Let `a`, `b` be two finite families of pairs of elements of `N`. For a labeling `p` of `N` let
`splits a p` be the number of pairs of the family `a` whose two elements have different labels. If

    c · splits a p ≤ k + m · splits b p

for every labeling `p` with two values, then `c · splits a g ≤ 2k + m · splits b g` for every
labeling `g` with values in a finite set `A`.

Proof: compose `g` with a uniformly random function `A → Bool`. Two different labels receive
different colors with probability `1/2`, so the expected number of split pairs is half of
`splits a g`, and likewise for `b`. Averaging the hypothesis and multiplying by two doubles the
additive constant only.

## Main results

* `QuantumCircuit.Wiring.split_sum`: the average over the functions `A → Bool`.
* `QuantumCircuit.Wiring.split_bound`: the inequality for labelings with several values.
-/

open Finset

noncomputable section

namespace QuantumCircuit.Wiring

variable {N E I A : Type*} [Fintype E] [Fintype I] [Fintype A] [DecidableEq A]

private theorem half (x y : A) :
    2 * (∑ p : A → Bool, if p x = p y then 0 else 1) =
      Fintype.card (A → Bool) * (if x = y then 0 else 1) := by
  by_cases he : x = y
  · simp [he]
  let flip := fun (p : A → Bool) (z : A) ↦ if z = x then !p z else p z
  have hi : Function.Involutive flip := by
    intro p
    funext z
    by_cases h : z = x <;> simp [flip, h]
  let f := fun (p : A → Bool) ↦ if p x = p y then 0 else 1
  have hf (p : A → Bool) : f p + f (flip p) = 1 := by
    simp only [f, flip, ↓reduceIte, Ne.symm he]
    cases p x <;> cases p y <;> decide
  rw [two_mul]
  change (∑ p, f p) + (∑ p, f p) = _
  conv_lhs => rhs; rw [← Equiv.sum_comp hi.toPerm f]
  rw [← sum_add_distrib]
  change (∑ p, (f p + f (flip p))) = _
  simp [hf, he]

/-- Twice the sum of `splits a (p ∘ g)` over all `p : A → Bool` is the number of such `p` times
`splits a g`. -/
theorem split_sum (a : E → N × N) (g : N → A) :
    2 * (∑ p : A → Bool, splits a (p ∘ g)) = Fintype.card (A → Bool) * splits a g := by
  unfold splits
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ ↦ half _ _

omit [Fintype A] in
variable [Finite A] in
/-- If `c · splits a p ≤ k + m · splits b p` for all `p : N → Bool`, then
`c · splits a g ≤ 2k + m · splits b g` for every `g : N → A` with `A` finite. -/
theorem split_bound (a : I → N × N) (b : E → N × N)
    {c k m : ℕ} (h : ∀ p : N → Bool, c * splits a p ≤ k + m * splits b p)
    (g : N → A) : c * splits a g ≤ 2 * k + m * splits b g := by
  let := Fintype.ofFinite A
  have hh := sum_le_sum (s := univ) fun p : A → Bool ↦ fun _ ↦ h (p ∘ g)
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_univ, ← mul_sum] at hh
  have ht := Nat.mul_le_mul_left 2 hh
  rw [mul_add, mul_left_comm 2 c, split_sum, mul_left_comm 2 m, split_sum,
    mul_left_comm c, mul_left_comm 2, mul_left_comm m, ← mul_add] at ht
  exact Nat.le_of_mul_le_mul_left ht Fintype.card_pos

end QuantumCircuit.Wiring

end

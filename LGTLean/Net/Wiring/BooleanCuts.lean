/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Diagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Passing a wire bound from binary cuts to partitions

A uniformly random two-coloring splits exactly half of the pairs
with distinct labels. Consequently the additive slack doubles but
the coefficient of the number of wires is unchanged.

This graph argument belongs with the circuit estimates in QICLean.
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

theorem split_sum (a : E → N × N) (g : N → A) :
    2 * (∑ p : A → Bool, splits a (p ∘ g)) = Fintype.card (A → Bool) * splits a g := by
  unfold splits
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ ↦ half _ _

omit [Fintype A] in
variable [Finite A] in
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

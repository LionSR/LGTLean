/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Diagram
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Moving all terminals from one node to another

The number of terminals in any surviving set cannot increase if
a terminal that reaches it was already in the original set.

This graph argument belongs with the circuit estimates in QICLean.
-/

open Finset

noncomputable section

namespace QuantumCircuit.Wiring

variable {V A : Type*} [DecidableEq V] [Fintype A] (f : A → V) (U : Finset V)

theorem sum_load :
    ∑ v ∈ U, load f v = ∑ a, if f a ∈ U then 1 else 0 := by
  unfold load
  rw [sum_comm]
  simp

theorem sum_load_univ [Fintype V] : ∑ v, load f v = Fintype.card A := by
  simp [sum_load]

theorem sum_load_le : ∑ v ∈ U, load f v ≤ Fintype.card A := by
  rw [sum_load, sum_boole, Nat.cast_id]
  exact (card_filter_le ..).trans_eq card_univ

theorem load_inj (g : A ↪ V) (v : V) : load g v ≤ 1 := by
  rw [load_eq]
  exact card_le_one.2 fun _ h _ h' ↦ g.injective ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm)

/-- Move everything at `u` to `v`. -/
def redirect (u v x : V) := if x = u then v else x

theorem sum_load_redirect {U W : Finset V} {u : V} (v : V) (hu : u ∈ U)
    (hw : W ⊆ U) : ∑ x ∈ W, load (redirect u v ∘ f) x ≤ ∑ x ∈ U, load f x := by
  rw [sum_load, sum_load]
  refine sum_le_sum fun a _ ↦ ?_
  by_cases h : f a = u
  · rw [h, ite_eq_left hu]
    split <;> decide
  simp only [Function.comp_apply, redirect, ite_eq_right h]
  split_ifs with h1 h2 <;> first | decide | exact False.elim (h2 (hw h1))

theorem load_redirect (u v x : V) :
    load (redirect u v ∘ f) x ≤ load f x + if x = v then load f u else 0 := by
  unfold load
  by_cases h : x = v
  · rw [ite_eq_left h, ← sum_add_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    simp only [Function.comp_apply, redirect]
    split_ifs <;> grind
  rw [ite_eq_right h, add_zero]
  refine sum_le_sum fun a _ ↦ ?_
  simp only [Function.comp_apply, redirect]
  split_ifs <;> grind

end QuantumCircuit.Wiring

end

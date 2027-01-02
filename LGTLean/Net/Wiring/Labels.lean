/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Diagram
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting the wires attached to the nodes of a graph

For a function `f : A → V` on a finite set, `load f v` is the number of `a` with `f a = v`. Think
of the elements of `A` as the ends of wires and of `f` as their attachment to nodes. This file
computes sums of `load f` over sets of nodes, and the effect of moving all ends from a node `u` to
a node `v`, which replaces `f` by `Function.update id u v ∘ f`:

* the load of `v` grows by at most `load f u`, and no other load grows;
* if `u ∈ U` and `W ⊆ U`, the total load of `W` after the move is at most that of `U` before it.

## Main results

* `QuantumCircuit.Wiring.sum_load`, `QuantumCircuit.Wiring.sum_load_univ`: sums of loads.
* `QuantumCircuit.Wiring.sum_load_redirect`, `QuantumCircuit.Wiring.load_redirect`: the effect of
  a move.
-/

open Finset

noncomputable section

namespace QuantumCircuit.Wiring

variable {V A : Type*} [DecidableEq V] [Fintype A] (f : A → V) (U : Finset V)

/-- The sum of `load f` over `U` is the number of `a` with `f a ∈ U`. -/
theorem sum_load :
    ∑ v ∈ U, load f v = ∑ a, if f a ∈ U then 1 else 0 := by
  unfold load
  rw [sum_comm]
  simp

/-- The sum of `load f` over all nodes is the cardinality of `A`. -/
theorem sum_load_univ [Fintype V] : ∑ v, load f v = Fintype.card A := by
  simp [sum_load]

/-- The sum of `load f` over any set of nodes is at most the cardinality of `A`. -/
theorem sum_load_le : ∑ v ∈ U, load f v ≤ Fintype.card A := by
  rw [sum_load, sum_boole, Nat.cast_id]
  exact (card_filter_le ..).trans_eq card_univ

/-- An injective function has all loads at most one. -/
theorem load_inj (g : A ↪ V) (v : V) : load g v ≤ 1 := by
  rw [load_eq]
  exact card_le_one.2 fun _ h _ h' ↦ g.injective ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm)

/-- Move all ends from the node `u ∈ U` to `v`. For `W ⊆ U` the total load of `W` after the move
is at most that of `U` before it, whether or not `v` lies in `W`. -/
theorem sum_load_redirect {U W : Finset V} {u : V} (v : V) (hu : u ∈ U)
    (hw : W ⊆ U) : ∑ x ∈ W, load (Function.update id u v ∘ f) x ≤ ∑ x ∈ U, load f x := by
  rw [sum_load, sum_load]
  refine sum_le_sum fun a _ ↦ ?_
  by_cases h : f a = u
  · rw [h, ite_eq_left hu]
    split <;> decide
  simp only [Function.comp_apply, Function.update_apply, id_eq, ite_eq_right h]
  split_ifs with h1 h2 <;> first | decide | exact False.elim (h2 (hw h1))

/-- After moving all ends from `u` to `v`, the load of `x` has grown by at most `load f u` if
`x = v`, and has not grown if `x ≠ v`. -/
theorem load_redirect (u v x : V) :
    load (Function.update id u v ∘ f) x ≤ load f x + if x = v then load f u else 0 := by
  unfold load
  by_cases h : x = v
  · rw [ite_eq_left h, ← sum_add_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    simp only [Function.comp_apply, Function.update_apply, id_eq]
    split_ifs <;> grind
  rw [ite_eq_right h, add_zero]
  refine sum_le_sum fun a _ ↦ ?_
  simp only [Function.comp_apply, Function.update_apply, id_eq]
  split_ifs <;> grind

end QuantumCircuit.Wiring

end

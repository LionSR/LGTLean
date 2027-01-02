/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Diagram
import Mathlib.Data.Fintype.Sum

/-!
# Prepend a partition of the wires to a circuit graph

Each new node consumes its input ends and sends one segment to the
next layer for each such end. The number of ports at all old nodes
is unchanged.

The circuit estimates belong in QICLean with the cut-rank interface.
-/

open Finset

noncomputable section

namespace QuantumCircuit.Wiring.Diagram

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (d : Diagram V) {f : V → A} (hf : Function.Surjective f)

/-- Add a layer whose gates are the parts of a partition. -/
abbrev prepend (d : Diagram V) {f : V → A} (hf : Function.Surjective f) : Diagram V where
  Node := A ⊕ d.Node
  Edge := V ⊕ d.Edge
  ends := Sum.elim (fun v ↦ (.inl (f v), .inr (d.input v)))
    (fun e ↦ (.inr (d.ends e).1, .inr (d.ends e).2))
  input v := .inl (f v)
  output := ⟨fun v ↦ .inr (d.output v), fun _ _ h ↦ d.output.injective (Sum.inr.inj h)⟩
  rooted p he b ho := by
    have hh := d.rooted (p ∘ Sum.inr) (fun e ↦ he (.inr e)) b ho
    rintro (a | n)
    · obtain ⟨v, rfl⟩ := hf a
      exact (he (.inl v)).trans (hh _)
    exact hh n

/-- Crossing edges consist of old crossings and the wires that must switch sides. -/
theorem splits_prepend (p : A ⊕ d.Node → Bool) :
    splits (d.prepend hf).ends p =
      (univ.filter (fun v ↦ p (.inl (f v)) ≠ p (.inr (d.input v)))).card +
        splits d.ends (p ∘ Sum.inr) := by
  unfold splits
  rw [Fintype.sum_sum_type]
  congr 1
  change (∑ v, if p (.inl (f v)) = p (.inr (d.input v)) then 0 else 1) = _
  simp only [← ite_not (p _ = p _) 1 0, sum_boole, Nat.cast_id]

theorem degree_old (n : d.Node) :
    (d.prepend hf).degree (Sum.inr n) = d.degree n := by
  simp only [degree, load, prepend, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sum_const_zero, zero_add, add_zero]
  omega

theorem degree_new (a : A) :
    (d.prepend hf).degree (Sum.inl a) = 2 * load f a := by
  simp only [degree, load, prepend, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sum_const_zero, add_zero, two_mul]

variable {d} {a w n : ℕ}

theorem Budget.prepend (h : d.Budget a w) (he : Fintype.card V = Fintype.card A + n)
    (hc : ∀ i, load f i ≤ a) :
    (d.prepend hf).Budget a (n + w) := by
  constructor
  · change Fintype.card (V ⊕ d.Edge) + _ = Fintype.card (A ⊕ d.Node) + _
    rw [Fintype.card_sum, Fintype.card_sum]
    have := h.count
    omega
  rintro (i | j)
  · rw [degree_new]
    exact Nat.mul_le_mul_left _ (hc i)
  rw [degree_old]
  exact h.ports j

end QuantumCircuit.Wiring.Diagram

end

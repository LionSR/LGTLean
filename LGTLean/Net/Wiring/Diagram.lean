/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Wiring of a circuit branch

The nodes represent gates and output terminals. Each wire segment
joins the gate writing the value to the next gate reading it, or
to an output terminal. Input ends are recorded separately. Every
component has an output.

The circuit estimates belong in QICLean with the cut-rank interface.
-/

open Finset

noncomputable section

namespace QuantumCircuit.Wiring

variable {N E A : Type*} [Fintype E]

/-- Count edges with different endpoint labels. -/
def splits (ends : E → N × N) [DecidableEq A] (p : N → A) :=
  ∑ e, if p (ends e).1 = p (ends e).2 then 0 else 1

/-- Number of wires arriving with a given label. -/
def load [DecidableEq N] (f : E → N) (v : N) :=
  ∑ e, if f e = v then 1 else 0

theorem load_eq [DecidableEq N] (f : E → N) (v : N) :
    load f v = (univ.filter fun e ↦ f e = v).card := by
  rw [load, sum_boole, Nat.cast_id]

theorem splits_eq (ends : E → N × N) [DecidableEq A] (p : N → A) :
    splits ends p = (univ.filter fun e ↦ p (ends e).1 ≠ p (ends e).2).card := by
  unfold splits
  simp only [← ite_not (p _ = p _) 1 0, sum_boole, Nat.cast_id]

theorem splits_eq_zero (ends : E → N × N) [DecidableEq A] (p : N → A) :
    splits ends p = 0 ↔ ∀ e, p (ends e).1 = p (ends e).2 := by
  simp [splits_eq, Finset.filter_eq_empty_iff]

/-- A branch has a wiring graph even for adaptive, nonunitary circuits. -/
structure Diagram (V : Type) where
  Node : Type
  Edge : Type
  [nodes : Fintype Node]
  [edges : Fintype Edge]
  [nodeDec : DecidableEq Node]
  [edgeDec : DecidableEq Edge]
  ends : Edge → Node × Node
  input : V → Node
  output : V ↪ Node
  rooted : ∀ p : Node → Bool, (∀ e, p (ends e).1 = p (ends e).2) →
    ∀ b, (∀ v, p (output v) = b) → ∀ n, p n = b

attribute [instance] Diagram.nodes Diagram.edges Diagram.nodeDec Diagram.edgeDec

namespace Diagram

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Count both internal incidences and incoming terminal wires. -/
def degree (d : Diagram V) (n : d.Node) :=
  load (fun e ↦ (d.ends e).1) n + load (fun e ↦ (d.ends e).2) n + load d.input n

/-- Cost, graph size and the largest total number of gate ports. -/
structure Budget (d : Diagram V) (a w : ℕ) : Prop where
  count : Fintype.card d.Edge + Fintype.card V = Fintype.card d.Node + w
  ports : ∀ n, d.degree n ≤ 2 * a

/-- No interaction, just an output for each wire. -/
def terminals (V : Type) [Fintype V] [DecidableEq V] : Diagram V where
  Node := V
  Edge := Empty
  ends := Empty.elim
  input := id
  output := Function.Embedding.refl _
  rooted _ _ _ h := h

theorem terminals_budget {a : ℕ} (ha : 0 < a) : (terminals V).Budget a 0 := by
  constructor
  · change Fintype.card Empty + _ = Fintype.card V + _
    rw [Fintype.card_eq_zero_iff.2 inferInstance, zero_add, Nat.add_zero]
  intro v
  change V at v
  change (∑ i : Empty, _) + (∑ i : Empty, _) + load (id : V → V) v ≤ 2 * a
  have he : univ.filter (fun i : V ↦ i = v) = {v} := by ext; simp
  simpa [load, he] using (show 1 ≤ 2 * a by omega)

end Diagram

end QuantumCircuit.Wiring

end

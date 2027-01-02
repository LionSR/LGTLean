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
# The wiring graph of a circuit branch

A circuit on the wires `V` is described here by a finite graph, a `Diagram V`. Its nodes stand for
the gates, where a wire on which no gate acts in a layer counts as a gate on one wire, and for the
output ends of the wires. An edge is a piece of a wire between two consecutive layers, or between
the last layer and an output end. Each wire `v` has an input node `input v`, where it enters the
circuit, and an output node `output v`; different wires have different output nodes. Every
connected component contains an output node. This is expressed by two-colorings: a coloring `p` of
the nodes constant on every edge, and equal to `b` at all output nodes, is equal to `b`
everywhere.

Two numbers control such a graph. For a labeling `p` of the nodes, `splits ends p` is the number
of edges whose ends have different labels. The condition `d.Budget a w` says

    (number of edges) + |V| = (number of nodes) + w,

and that each node has at most `2a` ends of edges and input wires attached to it. For a circuit
whose gates act on at most `a` wires, `w` is the sum of `arity - 1` over its gates.

## Main definitions

* `QuantumCircuit.Wiring.Diagram`, `QuantumCircuit.Wiring.Diagram.Budget`.
* `QuantumCircuit.Wiring.splits`, `QuantumCircuit.Wiring.load`.
* `QuantumCircuit.Wiring.Diagram.terminals`: the graph of the empty circuit.

## Main results

* `QuantumCircuit.Wiring.Diagram.terminals_budget`: the empty circuit has `w = 0`.
-/

open Finset

noncomputable section

namespace QuantumCircuit.Wiring

variable {N E A : Type*} [Fintype E]

/-- The number of edges whose two ends have different labels under `p`. -/
def splits (ends : E → N × N) [DecidableEq A] (p : N → A) :=
  ∑ e, if p (ends e).1 = p (ends e).2 then 0 else 1

/-- The number of indices `e` with `f e = v`. For an assignment `f` of wires to nodes this is the
number of wires attached to `v`. -/
def load [DecidableEq N] (f : E → N) (v : N) :=
  ∑ e, if f e = v then 1 else 0

/-- `load f v` is the cardinality of the fiber of `f` over `v`. -/
theorem load_eq [DecidableEq N] (f : E → N) (v : N) :
    load f v = (univ.filter fun e ↦ f e = v).card := by
  rw [load, sum_boole, Nat.cast_id]

/-- `splits ends p` as the cardinality of the set of edges with ends of different labels. -/
theorem splits_eq (ends : E → N × N) [DecidableEq A] (p : N → A) :
    splits ends p = (univ.filter fun e ↦ p (ends e).1 ≠ p (ends e).2).card := by
  unfold splits
  simp only [← ite_not (p _ = p _) 1 0, sum_boole, Nat.cast_id]

/-- No edge is split if and only if the labeling is constant on every edge. -/
theorem splits_eq_zero (ends : E → N × N) [DecidableEq A] (p : N → A) :
    splits ends p = 0 ↔ ∀ e, p (ends e).1 = p (ends e).2 := by
  simp [splits_eq, Finset.filter_eq_empty_iff]

/-- A finite graph with an input node for every wire and distinct output nodes, in which every
component contains an output node. -/
structure Diagram (V : Type) where
  /-- The nodes: the gates, including the single idle wires of each layer, and the output ends. -/
  Node : Type
  /-- The edges: pieces of wires between consecutive layers. -/
  Edge : Type
  /-- There are finitely many nodes. -/
  [nodes : Fintype Node]
  /-- There are finitely many edges. -/
  [edges : Fintype Edge]
  /-- Equality of nodes is decidable. -/
  [nodeDec : DecidableEq Node]
  /-- Equality of edges is decidable. -/
  [edgeDec : DecidableEq Edge]
  /-- The two end nodes of an edge. -/
  ends : Edge → Node × Node
  /-- The node at which a wire enters. -/
  input : V → Node
  /-- The output node of a wire. -/
  output : V ↪ Node
  /-- A two-coloring of the nodes that is constant on every edge and has the value `b` at all
  output nodes has the value `b` everywhere. -/
  rooted : ∀ p : Node → Bool, (∀ e, p (ends e).1 = p (ends e).2) →
    ∀ b, (∀ v, p (output v) = b) → ∀ n, p n = b

attribute [instance] Diagram.nodes Diagram.edges Diagram.nodeDec Diagram.edgeDec

namespace Diagram

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The number of ends of edges at the node `n` plus the number of wires entering there. -/
def degree (d : Diagram V) (n : d.Node) :=
  load (fun e ↦ (d.ends e).1) n + load (fun e ↦ (d.ends e).2) n + load d.input n

/-- The number of edges plus the number of wires is the number of nodes plus `w`, and every node
has degree at most `2a`. -/
structure Budget (d : Diagram V) (a w : ℕ) : Prop where
  /-- `|Edge| + |V| = |Node| + w`. -/
  count : Fintype.card d.Edge + Fintype.card V = Fintype.card d.Node + w
  /-- Every node has degree at most `2a`. -/
  ports : ∀ n, d.degree n ≤ 2 * a

/-- The graph of the empty circuit: one node for each wire, at which it enters and leaves, and no
edges. -/
def terminals (V : Type) [Fintype V] [DecidableEq V] : Diagram V where
  Node := V
  Edge := Empty
  ends := Empty.elim
  input := id
  output := Function.Embedding.refl _
  rooted _ _ _ h := h

/-- The graph of the empty circuit satisfies `Budget a 0` for every `a > 0`. -/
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

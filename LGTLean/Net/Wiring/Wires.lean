/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Diagram
import Mathlib.Data.Fintype.Sum

/-!
# Adding a first layer to the wiring graph of a circuit

Let `d` be a wiring graph on the wires `V` (`QuantumCircuit.Wiring.Diagram`), with an input node
for every wire, and let `f : V → A` be surjective. The fibers of `f` are the gates of a further
layer applied before the circuit; a wire on which no gate acts is a fiber of its own. The graph
`d.prepend hf` has the nodes `A` in addition to those of `d`, and for every wire `v` a new edge
from `f v` to the old input node of `v`. The wire `v` now enters at `f v`.

A labeling of the new graph splits the edges of `d` that it split before and the new edges of the
wires whose new and old input nodes have different labels. The degrees of the old nodes do not
change, and a new node has twice as many ends as its gate has wires. If `|V| = |A| + n`, the
number `w` with `(edges) + |V| = (nodes) + w` grows by `n`.

## Main definitions

* `QuantumCircuit.Wiring.Diagram.prepend`.

## Main results

* `QuantumCircuit.Wiring.Diagram.splits_prepend`: the number of split edges.
* `QuantumCircuit.Wiring.Diagram.Budget.prepend`: the count of nodes, edges and degrees.
-/

open Finset

noncomputable section

namespace QuantumCircuit.Wiring.Diagram

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (d : Diagram V) {f : V → A} (hf : Function.Surjective f)

/-- The graph `d` with a new node for every `a : A` and a new edge, for every wire `v`, from the
node `f v` to the former input node of `v`. -/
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

/-- A labeling of the new graph splits the old edges that its restriction splits, and one new edge
for each wire whose new and old input nodes have different labels. -/
theorem splits_prepend (p : A ⊕ d.Node → Bool) :
    splits (d.prepend hf).ends p =
      (univ.filter (fun v ↦ p (.inl (f v)) ≠ p (.inr (d.input v)))).card +
        splits d.ends (p ∘ Sum.inr) := by
  unfold splits
  rw [Fintype.sum_sum_type]
  congr 1
  change (∑ v, if p (.inl (f v)) = p (.inr (d.input v)) then 0 else 1) = _
  simp only [← ite_not (p _ = p _) 1 0, sum_boole, Nat.cast_id]

/-- Old nodes keep their degree: an input wire is replaced by the end of an edge. -/
theorem degree_old (n : d.Node) :
    (d.prepend hf).degree (Sum.inr n) = d.degree n := by
  simp only [degree, load, prepend, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sum_const_zero, zero_add, add_zero]
  omega

/-- The degree of a new node is twice the number of its wires. -/
theorem degree_new (a : A) :
    (d.prepend hf).degree (Sum.inl a) = 2 * load f a := by
  simp only [degree, load, prepend, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sum_const_zero, add_zero, two_mul]

variable {d} {a w n : ℕ}

/-- If `d.Budget a w`, `|V| = |A| + n` and every fiber of `f` has at most `a` elements, then the
new graph satisfies `Budget a (n + w)`. -/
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

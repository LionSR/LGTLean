/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestPartition
import LGTLean.Gauge.ForestBasis
import LGTLean.Net.Wiring.RootedCuts

/-!
# Cutting the wiring graph of a circuit into blocks with few outputs

The graph of the wires of a circuit (`QuantumCircuit.Wiring.Diagram`,
`LGTLean/Net/Wiring/Diagram.lean`) has a node for each gate and an output node for each wire
`v ∈ V`; the condition `d.Budget a w` says that `|Edge| + |V| = |Node| + w` and that every node has
degree at most `2a`. For a map `g` of the nodes, its blocks are its fibres, `splits d.ends g` is the
number of edges between different blocks, and `load (g ∘ d.output) x` is the number of outputs in
the block of `x`.

Let `b` be a family of pairs of wires that connects all of `V`, such that every two-colouring of the
nodes constant along the edges separates at most `k` of these pairs. Then for `a > 0` and every
`t > 0` there is a `g` such that each block has at most `2at` outputs, and

    t (|V| + splits d.ends g) ≤ t (w + 1 + k) + |V|.

One takes a maximal forest of the graph, which by the condition on `b` has at most `k + 1`
components, and divides it with `LGT.Lattice.ForestOn.partition`; the edges outside the forest are
counted by `w` and `k`.

## Main definitions

* `LGT.Lattice.Wiring.graph`: the diagram as a lattice.

## Main results

* `LGT.Lattice.Wiring.partition`.
-/

open Finset QuantumCircuit.Wiring

noncomputable section

namespace LGT.Lattice.Wiring

variable {V I : Type} [Fintype V] [Fintype I]
  (d : Diagram V) {a w k t : ℕ}

/-- The wiring graph as a lattice: every edge is oriented from its first to its second end, in the
order of the layers of the circuit. -/
def graph (d : Diagram V) : Lattice d.Node d.Edge :=
  ⟨fun e ↦ (d.ends e).1, fun e ↦ (d.ends e).2⟩

private theorem incidents (F : Finset d.Edge) (v : d.Node) :
    (graph d).incidences F v ≤ d.degree v := by
  have h : (graph d).incidences univ v ≤ d.degree v := by
    rw [incidences, sum_add_distrib]
    exact Nat.le_add_right ..
  exact le_trans (sum_le_sum_of_subset (subset_univ _)) h

private theorem capacity (ha : 0 < a) (ht : 0 < t) (h : d.Budget a w)
    (F : Finset d.Edge) : (graph d).Fits F t (2 * a * t) d.output := by
  intro v
  have hi := (incidents d F v).trans (h.ports v)
  have he : 2 * a * t = 2 * a + (t - 1) * (2 * a) := by
    rw [mul_comm (t - 1), ← mul_one_add, Nat.add_comm 1, Nat.sub_add_cancel ht]
  rw [he]
  exact Nat.add_le_add ((load_inj _ _).trans (by omega)) (Nat.mul_le_mul_left _ hi)

omit [Fintype V] in
private theorem chords (F : Finset d.Edge) (g : d.Node → d.Node) :
    splits d.ends g + F.card ≤ (graph d).changes F g + Fintype.card d.Edge := by
  have hh : (graph d).changes (univ \ F) g ≤ (univ \ F).card := by
    unfold changes
    simp only [← ite_not (_ = _) 1 0, sum_boole, Nat.cast_id]
    exact card_filter_le ..
  have he : (graph d).changes (univ \ F) g + (graph d).changes F g = splits d.ends g :=
    sum_sdiff (subset_univ F)
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hh
  have := card_le_univ F
  omega

/-- **Blocks with few outputs.** Let `d` satisfy `Budget a w` with `a > 0`, let the pairs `b i`
connect all wires to `o`, and let every two-colouring of the nodes that is constant along the edges
separate at most `k` of the pairs. For `t > 0` the nodes can be grouped by a map `g` into blocks
with at most `2at` outputs each, such that `t (|V| + splits d.ends g) ≤ t (w + 1 + k) + |V|`. -/
theorem partition (ha : 0 < a) (ht : 0 < t) (h : d.Budget a w)
    (o : V) (b : I → V × V)
    (hc : ∀ p : V → Bool, (∀ i, p (b i).1 = p (b i).2) → ∀ v, p v = p o)
    (hs : ∀ p : d.Node → Bool, splits d.ends p = 0 → splits b (p ∘ d.output) ≤ k) :
    ∃ g : d.Node → d.Node, (∀ x, load (g ∘ d.output) x ≤ 2 * a * t) ∧
      t * (Fintype.card V + splits d.ends g) ≤ t * (w + 1 + k) + Fintype.card V := by
  classical
  obtain ⟨F, -, hf, hp⟩ := forest_basis (graph d) univ
  have hn := components d F (fun p he e ↦ hp p he e (mem_univ e)) o b hc hs
  obtain ⟨g, hg, hm⟩ := hf.partition (d.output o) d.output (capacity d ha ht h F)
  refine ⟨g, hg, ?_⟩
  have h0 := h.count
  have h1 := chords d F g
  have h2 : Fintype.card V + splits d.ends g ≤ w + 1 + k + (graph d).changes F g := by
    omega
  refine (Nat.mul_le_mul_left _ h2).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_left hm _

end LGT.Lattice.Wiring

end

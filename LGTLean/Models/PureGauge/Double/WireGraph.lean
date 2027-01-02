/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Boundary
import LGTLean.Gauge.WirePartition
import LGTLean.Gauge.Lattices.TorusVariation

/-!
# Partitions of the wiring diagram of a circuit that prepares a ground state

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. At each vertex `v` there are three positions `s : LGT.SquareTorus.Bend` of a
corner, a pair `s.links v` of a horizontal and a vertical link that meet at `v`, of which at most
one ends there. Both are sides of the plaquette at `s.base v`. A wiring diagram `d`
(`QuantumCircuit.Wiring.Diagram`) is the graph of one branch of a circuit: the nodes are gates and
terminals, the edges are wires, and `d.output` assigns a node to each link. For a labeling `p` of
the nodes, `splits d.ends p` is the number of wires with different labels at their ends.

The hypothesis is the inequality `LGT.QuantumDouble.BoundaryCost d b k`: for every position `s` of a
corner and every labeling of the nodes with two labels, the number `n` of vertices at which the two
links of the corner have different labels satisfies `4 n ≤ 5 (k + b m)`, where `m` is the number of
wires with different labels at their ends. It holds if the branch has an output of sufficient
overlap with a ground state (`LGT.QuantumDouble.boundary_cost`).

* Let the gates act on at most `a ≥ 1` registers and let the join count be at most `w`
  (`d.Budget a w`). For every `t ≥ 1` the nodes can be divided into classes which contain at most
  `2 a t` output nodes each, such that the number `C` of wires between different classes satisfies
  `t (2 L² + C) ≤ t (w + 1 + 4 k) + 2 L²`.
* If each class of a partition of the nodes contains at most `r ^ 2` output nodes and `2 r ≤ L`,
  then `2 L² ≤ 5 r (2 k + b C)`.

The first bound divides a spanning forest of the graph into pieces, and the second is an
isoperimetric inequality on the torus. Together they give a lower bound on `w`.

## Main results

* `LGT.QuantumDouble.BoundaryCost.partition`, `LGT.QuantumDouble.BoundaryCost.boundary`.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquareTorus
open QuantumCircuit QuantumCircuit.Cut QuantumCircuit.Wiring
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

variable {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}
  {K : Finset ((ZMod L × ZMod L) × Bool) → (((ZMod L × ZMod L) × Bool) → Type) →
    (((ZMod L × ZMod L) × Bool) → Type) → Type 1}
  [QuantumCircuit.GateFamily K] {X : ((ZMod L × ZMod L) × Bool) → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {u v : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}
  {m w : ℕ}

variable {a b k : ℕ} {d : Diagram ((ZMod L × ZMod L) × Bool)}

private def comparisons : 𝒱 ⊕ 𝒱 ⊕ 𝒱 → ℰ × ℰ :=
  Sum.elim Bend.start.links (Sum.elim Bend.right.links Bend.top.links)

private theorem connected (p : ℰ → Bool)
    (hp : ∀ i, p (comparisons i).1 = p (comparisons i).2) (v : ℰ) :
    p v = p ((0, 0), false) := by
  refine corner_connected p (fun i ↦ ?_) v
  unfold cornerPair
  cases bend i
  exacts [hp (.inl i.1), hp (.inr (.inl i.1)), hp (.inr (.inr i.1))]

/-- Let `BoundaryCost d b k` hold, let the diagram `d` have gates on at most `a ≥ 1` registers
and join count at most `w`, and let `t ≥ 1`. Then the nodes can be labeled such that each
label occurs on at most `2 a t` output nodes, and the number `C` of wires with different
labels at their ends satisfies `t (2 L² + C) ≤ t (w + 1 + 4 k) + 2 L²`. -/
theorem BoundaryCost.partition (h : BoundaryCost d b k) (hd : d.Budget a w)
    (ha : 0 < a) {t : ℕ} (ht : 0 < t) :
    ∃ g : d.Node → d.Node, (∀ x, load (g ∘ d.output) x ≤ 2 * a * t) ∧
      t * (2 * L ^ 2 + splits d.ends g) ≤ t * (w + 1 + 4 * k) + 2 * L ^ 2 := by
  have he : 2 * L ^ 2 = Fintype.card ℰ := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ZMod.card, sq, mul_comm]
  rw [he]
  apply Lattice.Wiring.partition d ha ht hd ((0, 0), false) comparisons connected
  intro p hp
  let f := p ∘ d.output
  have hb (s : Bend) : 4 * splits s.links f ≤ 5 * k := by
    simpa only [hp, mul_zero, add_zero] using h s p
  have hh : splits comparisons f = splits Bend.start.links f +
      (splits Bend.right.links f + splits Bend.top.links f) := by
    rw [splits, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  change splits comparisons f ≤ _
  rw [hh]
  have := hb Bend.start
  have := hb Bend.right
  have := hb Bend.top
  omega

/-- Let `BoundaryCost d b k` hold and `2 r ≤ L`. For a labeling of the nodes in which each label
occurs on at most `r ^ 2` output nodes, the number `C` of wires with different labels at
their ends satisfies `2 L² ≤ 5 r (2 k + b C)`. -/
theorem BoundaryCost.boundary (h : BoundaryCost d b k)
    (g : d.Node → d.Node) {r : ℕ} (hL : 2 * r ≤ L)
    (hm : ∀ x, load (g ∘ d.output) x ≤ r ^ 2) :
    2 * L ^ 2 ≤ r * (5 * (2 * k + b * splits d.ends g)) := by
  refine (corner_variation _ hL hm).trans (Nat.mul_le_mul_left _ ?_)
  have := h.parts Bend.start g
  have := h.parts Bend.right g
  have := h.parts Bend.top g
  omega

end LGT.QuantumDouble

end

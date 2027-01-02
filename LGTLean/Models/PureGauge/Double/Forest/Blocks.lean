/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Clock

/-!
# A circuit of block gates for the gauge transformation with gauges on a forest

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

`Costed Γ d n F` (`ManyBody.Reversible.Costed`) says that a unitary circuit with gates on the cells
of `Γ`, of depth at most `d` and gate count at most `n`, maps the basis vector of `x` to that of
`F x` for every configuration `x`.

Let `r = p b` with `p, b ≥ 1`, and let every set of links of diameter at most `t`, `t ≥ 2 p`, be
allowed as one gate. Then `encode r` has a circuit of depth at most `2 b` with at most
`2 * chunks L p ^ 2` gates, without additional registers. Each gate does all updates for the ends of
links in one tile of side `p`. One layer is sufficient for the sources of the links outside the
forest. For the targets, the tiles of each rectangle of `b × b` tiles are treated in the order of
the sum of their two positions, in `2 b - 1` layers. The number of gates does not depend on `b`.

## Main results

* `LGT.QuantumDouble.Forest.source_batch`, `LGT.QuantumDouble.Forest.dest_batch`: the order of the
  updates is admissible.
* `LGT.QuantumDouble.Forest.batched`: the circuit.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

variable {p b : ℕ} {e f z : (ZMod L × ZMod L) × Bool} {c : Bool}

/-- For `p ≥ 1` and `2 p ≤ t` the updates at the sources of the links outside the forest can be
done in one layer, with one gate of diameter at most `t` for each tile of side `p`. -/
theorem source_batch (hp : 0 < p) (ht : 2 * p ≤ t) (r : ℕ) :
    Batched (forest L r)ᶜ (deps r false) (fun _ ↦ 0) 1 (block p false)
      (Small (linkGeometry L) t) := by
  refine ⟨fun S _ i _ h ↦ small hp ht _ _ S i h, fun _ _ ↦ by decide,
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ rfl, ?_⟩
  intro e he f hf _ z h h'
  rcases centers h h' with h | h | h
  · exact congrArg (address p) h
  · exact (outside he h).elim
  exact (outside hf h).elim

/-- For `p, b ≥ 1` and `2 p ≤ t` the updates at the targets of all links, for the forest with
rectangles of side `p b`, can be done in `2 b - 1` layers, with one gate of diameter at most
`t` for each tile of side `p`. -/
theorem dest_batch (hp : 0 < p) (hb : 0 < b) (ht : 2 * p ≤ t) :
    Batched univ (deps (p * b) true) (whenRight p b) (2 * b - 1) (block p true)
      (Small (linkGeometry L) t) := by
  refine ⟨fun S _ i _ h ↦ small hp ht _ _ S i h, fun e _ ↦ tick_lt p hb e,
    ?_, fun _ _ _ _ h ↦ congrArg (tick b) h, ?_⟩
  · intro e _ f _ h
    rcases mem_insert.1 h with rfl | h
    · exact le_rfl
    exact (follows hp hb h).elim (fun h ↦ (congrArg (tick b) h).le) LT.lt.le
  intro e _ f _ he z h h'
  rcases centers h h' with h | h | h
  · exact congrArg (address p) h
  · exact ((follows hp hb h).resolve_right he.symm.not_lt).symm
  exact (follows hp hb h).resolve_right he.not_lt

variable [Fintype G] [DecidableEq G]

/-- **Two gates per tile.** Let `p, b ≥ 1` and `2 p ≤ t`, and let all sets of links of diameter
at most `t` be allowed as gates. Then `encode (p * b)` has a circuit of depth at most `2 b`
with at most `2 * chunks L p ^ 2` gates. -/
theorem batched (hp : 0 < p) (hb : 0 < b) (ht : 2 * p ≤ t)
    (hΓ : HasBlocks Γ (Small (linkGeometry L) t)) :
    Costed Γ (2 * b) (2 * chunks L p ^ 2) (encode (G := G) (p * b)) := by
  have hr := Nat.mul_pos hp hb
  have hs := (source_batch hp ht _).compile (push_reads _ false)
    (reversible hr false (G := G)) hΓ
  have hd := (dest_batch hp hb ht).compile (push_reads _ true)
    (reversible hr true (G := G)) hΓ
  have he : write (push (L := L) (G := G) (p * b) true) univ = push (p * b) true := by
    funext x e
    simp [write]
  rw [he] at hd
  rw [encode_eq]
  exact (hs.then_do hd).mono (by omega) (by
    rw [two_mul]
    exact Nat.add_le_add (block_count _ _ _) (block_count _ _ _))

end LGT.QuantumDouble.Forest

end

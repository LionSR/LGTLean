/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Slots

/-!
# The order of the tiles inside the rectangles of a forest

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

Let `r = p b`, so that each rectangle is divided into tiles of side `p`, with at most `b` tiles in
each direction. Give the tile with the position `(i, j)` in its rectangle, `0 ≤ i, j < b`, the time
`i + j`. A link of the forest goes to the right or upwards and stays in its rectangle. So its two
ends lie in the same tile, or the time of the tile of its target is larger than that of its source.
This holds also in the rectangles cut off at the end of the torus.

The update of a link `e` at its target uses the gauge at the target, which is stored on the next
link `f` of the forest. Since the value of `f` is changed later, or together with `e` in the same
tile, all updates can be done in `2 b - 1` steps.

## Main definitions

* `LGT.QuantumDouble.Forest.tick`, `LGT.QuantumDouble.Forest.whenRight`: the time of a tile, and of
  the update of a link.

## Main results

* `LGT.QuantumDouble.Forest.tick_lt`: there are at most `2 b - 1` times.
* `LGT.QuantumDouble.Forest.advance`, `LGT.QuantumDouble.Forest.follows`: the order along the
  forest.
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

/-- The time of the tile with the numbers `i` in the whole torus: the sum of its two positions
inside its rectangle of `b × b` tiles. -/
def tick {n : ℕ} (b : ℕ) (i : Fin n × Fin n) := i.1.val % b + i.2.val % b

/-- The time of the update at the target of the link `e`, which is the time of the tile of its
target. -/
def whenRight (p b : ℕ) (e : ℰ) := tick b (block p true e)

/-- For `b ≥ 1` the times are less than `2 b - 1`. -/
theorem tick_lt (p : ℕ) (hb : 0 < b) (e : ℰ) : whenRight p b e < 2 * b - 1 := by
  have := Nat.mod_lt (block p true e).1.val hb
  have := Nat.mod_lt (block p true e).2.val hb
  unfold whenRight tick
  omega

private theorem change_tile (hp : 0 < p) (hb : 0 < b) {x : ZMod L}
    (hx : ¬ tip (p * b) x) :
    bucket p x = bucket p (x + 1) ∨ (bucket p x).val % b < (bucket p (x + 1)).val % b := by
  obtain ⟨he, hh⟩ := interior (Nat.mul_pos hp hb) hx
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hh
  have h₁ := Nat.div_add_mod (x.val / p) b
  have h₂ := Nat.div_add_mod ((x + 1).val / p) b
  rw [hh] at h₂
  have hl : x.val / p ≤ (x + 1).val / p := Nat.div_le_div_right (by omega)
  rcases hl.eq_or_lt with h | h
  · exact .inl (Fin.ext h)
  right
  change x.val / p % b < (x + 1).val / p % b
  omega

/-- For a link of the forest with rectangles of side `p b`, the source and the target lie in the
same tile of side `p`, or the time of the tile of the source is less than that of the tile
of the target. -/
theorem advance (hp : 0 < p) (hb : 0 < b) (he : e ∈ forest L (p * b)) :
    address p e.1 = block p true e ∨ tick b (address p e.1) < whenRight p b e := by
  rcases e with ⟨⟨x, y⟩, c⟩
  cases c
  · rcases change_tile hp hb (horizontal.1 he) with h | h
    · exact .inl (Prod.ext h rfl)
    exact .inr (Nat.add_lt_add_right h _)
  rcases change_tile hp hb (vertical.1 he).2 with h | h
  · exact .inl (Prod.ext rfl h)
  exact .inr (Nat.add_lt_add_left h _)

/-- If the register `f` holds the gauge at the target of `e`, then the targets of `e` and `f`
lie in the same tile, or the update of `e` is earlier than that of `f`. -/
theorem follows (hp : 0 < p) (hb : 0 < b) (hf : f ∈ useAt (p * b) (endpoint true e)) :
    block p true e = block p true f ∨ whenRight p b e < whenRight p b f := by
  have ha := advance hp hb (useAt_sub _ _ hf)
  have hh : f.1 = endpoint true e := congrArg Prod.fst (mem_useAt.1 hf).2
  rw [hh] at ha
  exact ha

end LGT.QuantumDouble.Forest

end

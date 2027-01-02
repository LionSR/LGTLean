/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Blocks
import LGTLean.Models.PureGauge.Double.Forest.Pairs
import LGTLean.Net.Visibility.Blocks
import LGTLean.Net.Visibility.Attains

/-!
# The largest rectangles for a given range and depth

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

Let `t ≥ 1` and `d ≥ 2`. This file chooses the side `r = spacing t d` of the rectangles such that
`encode r` has a circuit of depth at most `d` whose gates act on sets of links of diameter at most
`t`, and such that `t d ≤ 9 r`. So up to a constant factor the side is as large as the distance over
which the circuit can carry information. The number of gates is at most `4 L²` for `t = 1`, and
`2 * chunks L p ^ 2` with `p = ⌊t / 2⌋` for `t ≥ 2`, and does not depend on `d`.

For `t ≥ 2` the circuit is `LGT.QuantumDouble.Forest.batched` with tiles of side `p`, and for
`t = 1` the circuit `LGT.QuantumDouble.Forest.nearest` of two-site gates. For `t = 1` and `d ≤ 5`
the rectangles are single vertices, and `encode 1` is the identity.

## Main definitions

* `LGT.QuantumDouble.Forest.cellSide`, `LGT.QuantumDouble.Forest.spacing`,
  `LGT.QuantumDouble.Forest.budget`: the sides of the tiles and of the rectangles, and the number of
  gates.

## Main results

* `LGT.QuantumDouble.Forest.spacing_scale`: the inequality `t d ≤ 9 r`.
* `LGT.QuantumDouble.Forest.within`: the circuit.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit QuantumCircuit.UnitaryCircuit ManyBody.Visibility

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}
variable [Fintype G] [DecidableEq G] {d : ℕ}

/-- The side `max 1 ⌊t / 2⌋` of the tiles whose links are updated by one gate of diameter `t`. -/
def cellSide (t : ℕ) := max 1 (t / 2)

/-- The side of the rectangles for circuits of depth `d` with gates of diameter `t`:
`max 1 (⌊d / 2⌋ - 1)` for `t = 1`, and `⌊d / 2⌋` times the side of the tiles for `t ≠ 1`. -/
def spacing (t d : ℕ) :=
  if t = 1 then max 1 (d / 2 - 1) else cellSide t * (d / 2)

/-- The bound on the number of gates: `4 L²` for `t = 1`, and twice the number of tiles for
`t ≠ 1`. -/
def budget (L t : ℕ) := if t = 1 then 4 * L ^ 2 else 2 * chunks L (cellSide t) ^ 2

omit [NeZero L] in
/-- The side of the tiles is positive. -/
theorem side_pos (t : ℕ) : 0 < cellSide t := by unfold cellSide; omega

omit [NeZero L] in
/-- For `d ≥ 2` the side of the rectangles is positive. -/
theorem spacing_pos (t : ℕ) (hd : 2 ≤ d) : 0 < spacing t d := by
  unfold spacing
  split
  · omega
  exact Nat.mul_pos (side_pos _) (by omega)

omit [NeZero L] in
/-- For `t ≥ 1` and `d ≥ 2` the product `t d` is at most nine times the side of the rectangles. -/
theorem spacing_scale (ht : 0 < t) (hd : 2 ≤ d) : t * d ≤ 9 * spacing t d := by
  unfold spacing
  split
  next h => subst t; omega
  have h₁ : t ≤ 3 * cellSide t := by unfold cellSide; omega
  have h₂ : d ≤ 3 * (d / 2) := by omega
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)

/-- For rectangles of side one the forest has no links. -/
theorem forest_empty : forest L 1 = ∅ := by
  have hh := forest_card L 1
  have := NeZero.pos L
  rw [roots_card (by decide : 0 < 1), chunks, Nat.div_one, Nat.sub_add_cancel this] at hh
  exact card_eq_zero.1 (by omega)

omit [Fintype G] [DecidableEq G] in
/-- For rectangles of side one `encode 1` is the identity. -/
theorem singleton_tiles : encode (L := L) (G := G) 1 = id := by
  funext x
  have he : residual 1 x = x := by simp [funext_iff, residual, forest_empty]
  have hk : key 1 x = 1 := by
    funext v
    have hv : v ∈ roots L 1 := by
      by_contra hn
      have hm := reg_mem.2 hn
      rw [forest_empty] at hm
      exact notMem_empty _ hm
    exact ite_eq_left hv
  rw [encode, he, hk, gaugeAct_one, id_eq]

/-- **A circuit within a given depth.** For `t ≥ 1` and `d ≥ 2`, if all sets of links of diameter at
most `t` are allowed as gates, then `encode (spacing t d)` has a circuit of depth at most `d` with
at most `budget L t` gates. -/
theorem within (ht : 0 < t) (hd : 2 ≤ d) (hΓ : HasBlocks Γ (Small (linkGeometry L) t)) :
    Costed Γ d (budget L t) (encode (G := G) (spacing t d)) := by
  by_cases he : t = 1
  · subst t
    by_cases h : 4 ≤ d
    · have hc := nearest (G := G) (r := spacing 1 d) (spacing_pos 1 hd)
        (pairs_of_blocks hΓ (fun _ _ h ↦ h))
      refine hc.mono (by simp only [spacing, ↓reduceIte]; omega) ?_
      have hh := forest_card L (spacing 1 d)
      rw [roots_card (spacing_pos 1 hd)] at hh
      simp only [budget, ↓reduceIte]
      omega
    rw [show spacing 1 d = 1 by simp only [spacing, ↓reduceIte]; omega, singleton_tiles]
    exact Costed.id.mono (Nat.zero_le _) (Nat.zero_le _)
  rw [budget, ite_eq_right he, spacing, ite_eq_right he]
  exact (batched (side_pos t) (b := d / 2) (by omega)
    (by unfold cellSide; omega) hΓ).mono (by omega) le_rfl

end LGT.QuantumDouble.Forest

end

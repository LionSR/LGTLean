/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.BoundaryStage

/-!
# The number of pairs of neighbouring tiles

The `L × L` torus `LGT.squareTorus L` has the vertices `(x, y)`, `x, y : ZMod L`, and at each
vertex the horizontal link `((x, y), false)` to `(x + 1, y)` and the vertical link `((x, y), true)`
to `(x, y + 1)`. Coordinates are represented by `0, …, L - 1`. For `r ≥ 1` this range is cut into
intervals of `r` points, the last one possibly shorter, with the numbers `0, …, m`,
`m = (L - 1) / r` rounded down (`LGT.SquareTorus.Tile.index`). Products of two intervals are the
tiles. The boundary vertices are those with a coordinate that is the first or the last point of its
interval (`LGT.SquareTorus.Tile.Side`).

The layout `LGT.SquareTorus.Tile.tiles L r` records this structure for the computation of the
values `k (src e) * c (mark e) * (k (dst e))⁻¹` of all links from a gauge transformation `k` with
`k (0, 0) = 1` and two group elements `c false`, `c true`, the winding values. A link that crosses
the periodic seam has a mark, `false` for a horizontal and `true` for a vertical link; on a link
without a mark the middle factor is absent.

A link that leaves a tile leads to the next tile to the right or upwards, cyclically, so there are
at most `2 (m + 1)²` ordered pairs of different tiles joined by a link, however many links join
them. Inserted in the count of the gates in `LGT.GaugeSweep.Layout.Valid.cost` this gives a program
for all link values with

  `cost ≤ 2 L² + 4 (m + 1)² - 1`

two-site gates, one for each of the `2 L²` links and a number for each tile that does not depend on
`r`.

## Main results

* `LGT.SquareTorus.Tile.bridges` — the number of pairs of neighbouring tiles.
* `LGT.SquareTorus.Tile.cost` — the number of gates.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

/-- The pair of a tile and its right (`false`) or upper (`true`) neighbour. -/
private def neighbors (a : 𝓘 × Bool) :=
  (a.1, if a.2 then (a.1.1, next a.1.2) else (next a.1.1, a.1.2))

/-- There are at most `2 (m + 1)²` ordered pairs of different tiles joined by a link,
`m + 1 = (L - 1) / r + 1` the number of intervals. -/
theorem bridges (hr : 0 < r) : (ℓ).bridges.card ≤ ((L - 1) / r + 1) ^ 2 * 2 := by
  have hh : (ℓ).bridges ⊆ univ.image (neighbors (L := L) (r := r)) := by
    intro z hz
    obtain ⟨hp, hd⟩ := mem_filter.1 hz
    obtain ⟨⟨⟨x, y⟩, d⟩, -, rfl⟩ := mem_image.1 hp
    refine mem_image.2 ⟨((index r x, index r y), d), mem_univ _, ?_⟩
    cases d
    · have h : index r (x + 1) ≠ index r x := fun h ↦ hd (Prod.ext h.symm rfl)
      exact Prod.ext rfl (Prod.ext (across hr h).symm rfl)
    have h : index r (y + 1) ≠ index r y := fun h ↦ hd (Prod.ext rfl h.symm)
    exact Prod.ext rfl (Prod.ext rfl (across hr h).symm)
  refine (card_le_card hh).trans (card_image_le.trans_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, ← sq]

/-- The program of `LGT.GaugeSweep.Layout.Timing.route` for the tiles has at most
`2 L² + 4 ((L - 1) / r + 1)² - 1` gates. -/
theorem cost (hr : 0 < r) : (ℓ).cost + 1 ≤
    2 * L ^ 2 + 4 * ((L - 1) / r + 1) ^ 2 := by
  have hh := (valid (L := L) hr).cost
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card, ← sq] at hh
  have := bridges (L := L) hr
  omega

end LGT.SquareTorus.Tile

end

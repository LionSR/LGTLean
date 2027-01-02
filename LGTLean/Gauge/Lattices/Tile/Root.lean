/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.Root
import LGTLean.Gauge.Sweep.ControlRelease

/-!
# Reaching all tiles from the tile of the origin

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

This file verifies two hypotheses of the programs in `LGTLean.Gauge.Sweep`. First, each tile
`(i, j) ≠ (0, 0)` is entered by a link between boundary vertices that does not cross the seam and
comes from a tile with a smaller sum of the numbers `i + j`. Second, each of the two marks occurs
on a link that ends at the origin, namely on `((-1, 0), false)` and on `((0, -1), true)`.

## Main definitions

* `LGT.SquareTorus.Tile.level` — the sum of the two numbers of a tile.

## Main results

* `LGT.SquareTorus.Tile.rooted` — the tiles are reached from the home tile.
* `LGT.SquareTorus.Tile.readable` — both marks occur on links into the home tile.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

/-- The sum `i + j` of the two numbers of the tile `(i, j)`. -/
def level (i : 𝓘) := i.1.val + i.2.val

/-- The origin is a boundary vertex, and each other tile is entered by an unmarked link between
boundary vertices from a tile of smaller level. -/
theorem rooted (hr : 0 < r) : (ℓ).Rooted level := by
  refine ⟨core.2 (.inl side_zero), ?_⟩
  rintro ⟨i, j⟩ h
  by_cases hi : i = index r (0 : ZMod L)
  · have hj : j ≠ index r (0 : ZMod L) := fun hj ↦ h (Prod.ext hi hj)
    obtain ⟨hn, -, ht⟩ := bridge hr hj
    refine ⟨((low i, low j - 1), true), ⟨core.2 (.inl (side_low hr i)),
      core.2 (.inl (side_low hr i))⟩, ?_, ?_, ?_⟩
    · simp [tiles, marker, hn]
    · change (index r (low i), index r (low j - 1 + 1)) = (i, j)
      rw [sub_add_cancel, low_index hr, low_index hr]
    change (index r (low i)).val + _ < i.val + j.val
    rw [low_index hr]
    exact Nat.add_lt_add_left ht _
  obtain ⟨hn, -, ht⟩ := bridge hr hi
  refine ⟨((low i - 1, low j), false), ⟨core.2 (.inr (side_low hr j)),
    core.2 (.inr (side_low hr j))⟩, ?_, ?_, ?_⟩
  · simp [tiles, marker, hn]
  · change (index r (low i - 1 + 1), index r (low j)) = (i, j)
    rw [sub_add_cancel, low_index hr, low_index hr]
  change _ + (index r (low j)).val < i.val + j.val
  rw [low_index hr]
  exact Nat.add_lt_add_right ht _

/-- Each of the two marks occurs on a link between boundary vertices that ends in the home tile. -/
theorem readable : (ℓ).Readable := by
  rintro (_ | _)
  · exact ⟨((-1, 0), false), ⟨core.2 (.inr side_zero), core.2 (.inr side_zero)⟩,
      by simp [tiles, marker], by simp [tiles, Layout.dst, Layout.home, squareTorus]⟩
  exact ⟨((0, -1), true), ⟨core.2 (.inl side_zero), core.2 (.inl side_zero)⟩,
    by simp [tiles, marker], by simp [tiles, Layout.dst, Layout.home, squareTorus]⟩

end LGT.SquareTorus.Tile

end

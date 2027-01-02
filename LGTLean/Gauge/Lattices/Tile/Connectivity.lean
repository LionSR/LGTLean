/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.Root

/-!
# The boundary of a tile is connected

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

The main result `LGT.SquareTorus.Tile.connected` says that the boundary vertices of each tile are
connected by links inside the tile between boundary vertices, without links across the seam. A
vertex on a horizontal side is joined along this side to the left side, and a vertex on a vertical
side along it to the lower side; hence every boundary vertex is joined to the lower left corner.

## Main results

* `LGT.SquareTorus.Tile.connected` — the boundary of each tile is connected by unmarked links.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

/-- For `r ≥ 1`, a property that holds at one boundary vertex of a tile, and that is preserved
along the unmarked links between boundary vertices inside the tile, holds at all boundary vertices
of the tile. -/
theorem connected (hr : 0 < r) : (ℓ).Connected := by
  intro i P hp h
  have row (x y : ZMod L) (hx : index r x = i.1) (hy : index r y = i.2)
      (hs : Side r y) : P (x, y) ↔ P (low i.1, y) := by
    refine along hr (fun z ↦ P (z, y)) (fun z hz hz' hn ↦ ?_) hx
    apply h ((z, y), false)
    · exact (ℓ).mem_outgoing.2 ⟨⟨core.2 (.inr hs), core.2 (.inr hs)⟩, Prod.ext hz hy⟩
    · exact Prod.ext hz' hy
    simp [tiles, marker, hn]
  have col (x y : ZMod L) (hx : index r x = i.1) (hy : index r y = i.2)
      (hs : Side r x) : P (x, y) ↔ P (x, low i.2) := by
    refine along hr (fun z ↦ P (x, z)) (fun z hz hz' hn ↦ ?_) hy
    apply h ((x, z), true)
    · exact (ℓ).mem_outgoing.2 ⟨⟨core.2 (.inl hs), core.2 (.inl hs)⟩, Prod.ext hx hz⟩
    · exact Prod.ext hx hz'
    simp [tiles, marker, hn]
  have corner (v : 𝒱) (hv : v ∈ (ℓ).bank i) : P v ↔ P (low i.1, low i.2) := by
    obtain ⟨hs, hx, hy⟩ := bank.1 hv
    rcases hs with hs | hs
    · exact (col _ _ hx hy hs).trans (row _ _ hx (low_index hr _) (side_low hr _))
    exact (row _ _ hx hy hs).trans (col _ _ (low_index hr _) hy (side_low hr _))
  obtain ⟨v, hv, ht⟩ := hp
  exact fun u hu ↦ (corner u hu).2 ((corner v hv).1 ht)

end LGT.SquareTorus.Tile

end

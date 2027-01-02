/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Step
import LGTLean.Gauge.Sweep.Layout
import LGTLean.Gauge.Lattices.SquareTorus

/-!
# The square torus divided into tiles

The `L × L` torus `LGT.squareTorus L` has the vertices `(x, y)`, `x, y : ZMod L`, and at each
vertex the horizontal link `((x, y), false)` to `(x + 1, y)` and the vertical link `((x, y), true)`
to `(x, y + 1)`. Coordinates are represented by `0, …, L - 1`. For `r ≥ 1` this range is cut into
intervals of `r` points, the last one possibly shorter, with the numbers `0, …, m`,
`m = (L - 1) / r` rounded down (`LGT.SquareTorus.Tile.index`). Products of two intervals are the
tiles. The boundary vertices are those with a coordinate that is the first or the last point of its
interval (`LGT.SquareTorus.Tile.Side`).

This file puts the division in the form of a layout `LGT.GaugeSweep.Layout`, the input of the
programs in `LGTLean.Gauge.Sweep`, which compute the values
`k (src e) * c (mark e) * (k (dst e))⁻¹` of all links from a gauge transformation `k`, equal to `1`
at the root, and the values `c` of the marks. The root is `(0, 0)`. The marks are `false` on the
horizontal links that end in the column `0` and `true` on the vertical links that end in the row
`0`. The pivot of a tile, whose site is used as its buffer, is the horizontal link at the lower
left corner. The conditions `LGT.GaugeSweep.Layout.Valid` hold, because a link with an end that is
not a boundary vertex stays inside one tile and does not cross the seam.

## Main definitions

* `LGT.SquareTorus.Tile.marker` — the marks of the links that cross the seam.
* `LGT.SquareTorus.Tile.tiles` — the layout.

## Main results

* `LGT.SquareTorus.Tile.valid` — the conditions on a layout hold.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r

/-- The mark of a link that crosses the periodic seam: `false` for a horizontal link that ends in
the column `0`, `true` for a vertical link that ends in the row `0`. The other links have none. -/
def marker (e : ℰ) : Option Bool :=
  if e.2 then if e.1.2 + 1 = 0 then some true else none
  else if e.1.1 + 1 = 0 then some false else none

open scoped Classical in
/-- The `L × L` torus divided into tiles of `r × r` vertices, those in the last column and the last
row possibly smaller. The boundary vertices are those with a coordinate that is the first or the
last point of its interval. The root is `(0, 0)`, and the pivot of a tile is the horizontal link at
its lower left corner. -/
def tiles (L r : ℕ) [NeZero L] :
    Layout (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) (Axis L r × Axis L r) Bool where
  graph := squareTorus L
  root := (0, 0)
  mark := marker
  owner v := (index r v.1, index r v.2)
  core := univ.filter fun v ↦ Side r v.1 ∨ Side r v.2
  pivot i := ((low i.1, low i.2), false)

local notation "ℓ" => tiles L r

variable {v : ZMod L × ZMod L} {i : Axis L r × Axis L r}

/-- A vertex is a boundary vertex if and only if one of its coordinates is the first or the last
point of its interval. -/
@[simp] theorem core : v ∈ (ℓ).core ↔ Side r v.1 ∨ Side r v.2 := by simp [tiles]

/-- The boundary vertices of the tile `i`. -/
@[simp] theorem bank :
    v ∈ (ℓ).bank i ↔ (Side r v.1 ∨ Side r v.2) ∧ index r v.1 = i.1 ∧ index r v.2 = i.2 := by
  rw [Layout.mem_bank, core]
  exact and_congr_right fun _ ↦ Prod.ext_iff

/-- For `r ≥ 1` the layout is valid: the pivots are boundary links in their own tiles, and each
link that is not a boundary link stays in one tile and has no mark. -/
theorem valid (hr : 0 < r) : (ℓ).Valid := by
  constructor
  · intro i
    change (index r (low i.1), index r (low i.2)) = _
    rw [low_index hr, low_index hr]
  · intro i
    exact ⟨core.2 (.inl (side_low hr i.1)), core.2 (.inr (side_low hr i.2))⟩
  rintro ⟨⟨x, y⟩, b⟩ he
  cases b
  · obtain ⟨h0, h⟩ := (step_sides hr x).resolve_right
      (fun hh ↦ he ⟨core.2 (.inl hh.1), core.2 (.inl hh.2)⟩)
    exact ⟨Prod.ext h.symm rfl, fun m hm ↦ by simp [tiles, marker, h0] at hm⟩
  obtain ⟨h0, h⟩ := (step_sides hr y).resolve_right
    (fun hh ↦ he ⟨core.2 (.inr hh.1), core.2 (.inr hh.2)⟩)
  exact ⟨Prod.ext rfl h.symm, fun m hm ↦ by simp [tiles, marker, h0] at hm⟩

end LGT.SquareTorus.Tile

end

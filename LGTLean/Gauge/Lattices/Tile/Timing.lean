/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.Endpoint
import LGTLean.Gauge.Lattices.SquareTorusLinks

/-!
# Computing the interior links of the tiles row by row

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

The links with an end that is not a boundary vertex are computed in the order of
`LGT.SquareTorus.Tile.priority`: for `y = 0, 1, …` first the horizontal links of the row `y`, then
the vertical links from the row `y` to the row `y + 1`. For a vertex `v` that is not a boundary
vertex, the first link at `v` is the vertical link that ends at `v`, and the last one is the
vertical link that starts at `v`. Hence its gauge is needed only while the row of `v` is treated.
This is the structure `LGT.GaugeSweep.Layout.Timing`.

## Main definitions

* `LGT.SquareTorus.Tile.inLink` — the vertical link that ends at a vertex.
* `LGT.SquareTorus.Tile.priority` — the time of a link.
* `LGT.SquareTorus.Tile.timing` — the order with the first and last links of the vertices.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

/-- The vertical link that ends at the vertex `v`. -/
def inLink (v : 𝒱) : ℰ := ((v.1, v.2 - 1), true)

/-- The time of a link that starts in the row `y`: `2 y` for a horizontal link and `2 y + 1` for a
vertical link. -/
def priority (e : ℰ) := 2 * e.1.2.val + if e.2 then 1 else 0

variable {v : ZMod L × ZMod L} {e : (ZMod L × ZMod L) × Bool}

private theorem incident (h : (ℓ).Incident e v) :
    inLink v = e ∨ torusUp v = e ∨ priority e = 2 * v.2.val := by
  rcases e with ⟨⟨x, y⟩, d⟩
  rcases h with rfl | rfl <;> cases d <;>
    simp [inLink, torusUp, tiles, squareTorus, priority]

/-- The second coordinate of a vertex that is not a boundary vertex is not a side coordinate. -/
theorem interior_row (h : v ∉ (ℓ).core) : ¬Side r v.2 :=
  fun hv ↦ h (core.2 (.inr hv))

/-- The vertical link that ends at `v = (x, y)`, not a boundary vertex, has the time `2 y - 1`. -/
theorem incoming_time (h : v ∉ (ℓ).core) :
    priority (inLink v) + 1 = 2 * v.2.val := by
  have hh := prev_val (interior_pos (interior_row h))
  simp only [inLink, priority, ↓reduceIte]
  omega

/-- The order of the links by rows. The first link at a vertex `v` that is not a boundary vertex is
the vertical link that ends at `v`, the last one the vertical link that starts at `v`. The order
does not depend on the group or the input. -/
def timing (L : ℕ) [NeZero L] (hr : 0 < r) : (tiles L r).Timing where
  down := inLink
  up := torusUp
  score := priority
  enters v _ := by simp [inLink, tiles, squareTorus]
  leaves _ _ := rfl
  escape v hv := by
    intro h
    have hn := LGT.val_add_one_of_ne_zero (interior_next hr (interior_row hv))
    have he : v.2 + 1 = v.2 := congrArg Prod.snd h
    rw [he] at hn
    omega
  different v hv := by
    have hh := incoming_time hv
    intro he
    rw [he] at hh
    change 2 * v.2.val + 1 + 1 = 2 * v.2.val at hh
    omega
  first v hv e he hn := by
    have hh := incoming_time hv
    rcases (incident he).resolve_left hn with rfl | h
    · change priority (inLink v) < 2 * v.2.val + 1
      omega
    omega
  last v hv e he hn := by
    have hh := incoming_time hv
    change priority e < 2 * v.2.val + 1
    rcases incident he with rfl | h | h
    · omega
    · exact False.elim (hn h)
    omega

end LGT.SquareTorus.Tile

end

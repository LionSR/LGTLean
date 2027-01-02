/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.LayoutTree
import LGTLean.Gauge.Sweep.Frame
import LGTLean.Gauge.Lattices.Tile.Width
import LGTLean.Gauge.Lattices.Tile.Root
import LGTLean.Gauge.Lattices.Tile.Connectivity
import LGTLean.Gauge.Sweep.Closure

/-!
# A program for the link values on a torus of tiles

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

The result of this directory is a reversible program (`LGT.GaugeSweep.Layout.Route`) that computes
the values of all `2 L²` links with at most

  `2 L² + (m + 1)²`

two-site gates, on sites that store at most `max 5 (6 r - 2)` group elements, one site for each
link. It starts from records in which each gauge is stored at a single site and the two winding
values at the pivot of the home tile. For `m ≥ 1` the boundary links cost at most `2 (m + 1)²`
steps on pairs of tiles, one for each ordered pair of neighbouring tiles
(`LGT.SquareTorus.Tile.perimeter`); the interior links and the transport of the boundary links to
their sites cost one gate for each link that is not a pivot, `2 L² - (m + 1)²` in number. If there
is only one tile, the boundary costs nothing.

## Main results

* `LGT.SquareTorus.Tile.perimeter` — the program for the links between boundary vertices.
* `LGT.SquareTorus.Tile.program` — the program for all links.
-/

open Finset LGT.GaugeSweep ManyBody.Routing
open LGT.SquareTorus.Tile.Grid

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r
local notation "𝓂" => (L - 1) / r


variable (G : Type) [Group G]

/-- Let `r ≥ 1` and let there be at least two intervals. At most `2 (m + 1)²` steps on pairs of
tiles lead from the gauges at the boundary vertices and the winding values in the home tile to the
values of all links between boundary vertices, each stored in the tile where the link starts. -/
theorem perimeter (hr : 0 < r) (hm : 0 < 𝓂) :
    Path ((ℓ).Small (capacity r)) ((ℓ).agrees (G := G))
      (2 * (𝓂 + 1) ^ 2) (ℓ).loaded (ℓ).readyLinks := by
  have h := grid_tree hr hm
  have hh := (early_flow h.toSeams).close G h.tree (room hr) (rooted hr).1 (connected hr)
    (local_plain hm) (Grid.disjoint h) (contacts hr hm)
  refine hh.mono ?_
  rw [h.tree.size, Fintype.card_prod, Fintype.card_fin, ← sq]
  have ht : 0 < (𝓂 + 1) ^ 2 := by positivity
  omega

/-- **The program for all links.** For `r ≥ 1`, at most `2 L² + ((L - 1) / r + 1)²` two-site gates,
with at most `max 5 (6 r - 2)` group elements at each site, compute the value of each link at its
site. -/
theorem program (hr : 0 < r) :
    (ℓ).Route G (capacity r) (2 * L ^ 2 + (𝓂 + 1) ^ 2)
      ((timing L hr).running ∅) Layout.output := by
  have hb : 0 < capacity r := by unfold capacity; omega
  by_cases hm : 0 < 𝓂
  · refine (Layout.route_of_boundary G (valid hr) (width hr) hb (room hr) readable
      (perimeter G hr hm)).mono ?_
    have he := (valid (L := L) hr).outputs
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin, ← sq] at he
    omega
  have hs : Subsingleton (Axis L r) := ⟨fun i j ↦ Fin.ext (by omega)⟩
  have hh : ∀ d, ∃ e, (ℓ).mark e = some d := by
    intro d
    obtain ⟨e, _, he, _⟩ := readable (L := L) (r := r) d
    exact ⟨_, he⟩
  refine (Layout.Timing.route_one G (valid hr) (width hr) hb (rooted hr).1
    (connected hr) hh (fun i ↦ (room hr).fits (i := i) (empty_subset _) _ Subset.rfl)).mono ?_
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, ← sq]
  omega

end LGT.SquareTorus.Tile

end

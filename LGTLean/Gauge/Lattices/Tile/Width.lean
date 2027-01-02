/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Timing
import LGTLean.Gauge.Lattices.Tile.Size
import LGTLean.Gauge.Sweep.Sweep

/-!
# The memory needed for the interior links of the tiles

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

The links with an end that is not a boundary vertex are computed row by row
(`LGT.SquareTorus.Tile.timing`). After a set `S` of links that contains with a link all earlier
ones, the vertices in use are those that are not boundary vertices, whose incoming vertical link is
in `S` and whose outgoing vertical link is not. There is at most one in each column: if two
vertices in use lie in one column, the outgoing link of the lower one is earlier than the incoming
link of the upper one, or equal to it, and hence in `S`. So a tile has at most `r` vertices in use.
With its boundary vertices and the two winding values this is at most
`capacity r = max 5 (6 r - 2)` group elements.

## Main results

* `LGT.SquareTorus.Tile.frontier` — at most `r` vertices of a tile are in use.
* `LGT.SquareTorus.Tile.width` — the memory bound for the interior links.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

variable (hr : 0 < r) {u v : ZMod L × ZMod L}
  {S : Finset ((ZMod L × ZMod L) × Bool)}

private theorem no_pair (h : Earlier (ℓ).inner (timing L hr).score S)
    (hu : u ∈ (timing L hr).frontier S) (hv : v ∈ (timing L hr).frontier S)
    (hx : u.1 = v.1) : v.2.val ≤ u.2.val := by
  obtain ⟨hu', _, ha⟩ := (timing L hr).mem_frontier.1 hu
  obtain ⟨hv', hb, _⟩ := (timing L hr).mem_frontier.1 hv
  by_contra! hlt
  apply ha
  rcases (show u.2.val + 1 ≤ v.2.val from hlt).eq_or_lt with he | he
  · have he' : u.2 = v.2 - 1 := by
      apply ZMod.val_injective
      have := prev_val (interior_pos (interior_row hv'))
      omega
    have hh : torusUp u = inLink v := congrArg (fun w ↦ (w, true)) (Prod.ext hx he')
    change torusUp u ∈ S
    rw [hh]
    exact hb
  refine h.2 _ hb _ ((ℓ).mem_inner.2 ((timing L hr).last_inner hu')) ?_
  have ht := incoming_time hv'
  change 2 * u.2.val + 1 < priority (inLink v)
  omega

/-- At every stage of the sweep, at most `r` vertices of a tile, other than boundary vertices, have
their gauges in memory. -/
theorem frontier (h : Earlier (ℓ).inner (timing L hr).score S) (i : 𝓘) :
    (((timing L hr).frontier S).filter fun v ↦ (ℓ).owner v = i).card ≤ r := by
  refine le_trans ?_ (line_card hr i.1)
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · exact fun v hv ↦ mem_filter.2 ⟨mem_univ _, congrArg Prod.fst (mem_filter.1 hv).2⟩
  intro u hu v hv hx
  have h1 := (mem_filter.1 hu).1
  have h2 := (mem_filter.1 hv).1
  exact Prod.ext hx (ZMod.val_injective _ (le_antisymm
    (no_pair hr h h2 h1 hx.symm) (no_pair hr h h1 h2 hx)))

/-- At every stage of the sweep, the gauges and winding values stored for a tile are at most
`capacity r = max 5 (6 r - 2)` in number. -/
theorem width : (timing L hr).Width (capacity r) := by
  intro S hs i
  have h1 := bank_card hr i
  have h2 := frontier hr hs i
  have h3 : ((timing L hr).kept S i).card ≤ ((ℓ).bank i).card +
      (((timing L hr).frontier S).filter fun v ↦ (ℓ).owner v = i).card := by
    rw [Layout.Timing.kept, filter_union]
    exact card_union_le ..
  have hv := (card_le_card (erase_subset (ℓ).root _)).trans h3
  have hk := card_le_univ ((ℓ).central ((ℓ).live S) i)
  rw [Fintype.card_bool] at hk
  exact (Nat.add_le_add hv hk).trans (le_trans
    (Nat.add_le_add_right (Nat.add_le_add_left (h2.trans (by omega : r ≤ 2 * r)) _) _) h1)

end LGT.SquareTorus.Tile

end

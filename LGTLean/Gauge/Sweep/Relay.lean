/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Root
import LGTLean.Gauge.Sweep.ControlRelease
import LGTLean.Net.Routing.Placement

/-!
# The values of all boundary links from the boundary gauges

The setting is a layout `l : LGT.GaugeSweep.Layout V E I M`: a directed graph with vertices `V`,
links `E` and a root vertex, in which a link may carry a mark `m : M`; a division of the vertices
into blocks `i : I`; a finite set `l.core` of vertices, called boundary vertices here; and one
chosen link for every block, its pivot. For a group `G`, an input `x = (k, c)` consists of a gauge
transformation `k : V → G` with `k root = 1` and of a control value `c m : G` for every mark. The
value of the link `e` is

  `u e = k (src e) * c (mark e) * (k (dst e))⁻¹`   (`LGT.GaugeSweep.Layout.result`),

without the middle factor if `e` has no mark. A link with both ends at boundary vertices is a
boundary link, every other link an interior link. The home block is the block of the root.

A record (`LGT.GaugeSweep.Bag`) is a list of vertices, marks and links; a site with this record
knows the values `k v`, `c m` and `u e` of its entries. A reversible program
(`ManyBody.Routing.Path`) changes the records of one site at no cost, or of two sites at cost one,
such that the sites involved together determine the same data before and after; the costs in the
statements are upper bounds. At all times the record of each site is determined by at most `b` group
elements (`LGT.GaugeSweep.Layout.Small`). In this file the sites are first the blocks, and then the
links, with the buffer of a block at its pivot.

At the start each block stores the gauges at its boundary vertices, and the home block the control
values (`LGT.GaugeSweep.Layout.loaded`). At the end each block stores the values of the boundary
links that start in it, and nothing else (`LGT.GaugeSweep.Layout.readyLinks`). The program
`LGT.GaugeSweep.Layout.relay` has five stages: copy the control values to all blocks (`|I| - 1`
steps), compute the boundary links (one step for each ordered pair of blocks joined by a link),
undo the copies (`|I| - 1`), remove the control values from the home block (`|M|`), and remove the
boundary gauges (`|I| - 1`). The total is `LGT.GaugeSweep.Layout.relayCost`.

## Main definitions

* `LGT.GaugeSweep.Layout.relayCost` — the number `3 (|I| - 1) + |bridges| + |M|`.
* `LGT.GaugeSweep.Layout.place` — records of the blocks put at the pivots of the link register.

## Main results

* `LGT.GaugeSweep.Layout.relay` — the program on the blocks.
* `LGT.GaugeSweep.Layout.place_relay` — the same program on the sites of the links.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable [Fintype I]

/-- The cost of the boundary program: `3 (|I| - 1)`, plus the number of ordered pairs of different
blocks joined by a boundary link, plus the number of marks. -/
def relayCost (l : Layout V E I M) :=
  3 * (Fintype.card I - 1) + l.bridges.card + Fintype.card M

/-- The records at the start of the boundary stage: each block has the gauges at its boundary
vertices, the home block also all control values. -/
def loaded (l : Layout V E I M) := l.buffers (l.central univ) (fun _ ↦ ∅)

/-- The records at the end of the boundary stage: the block `i` has the values of the boundary
links that start in `i`, and nothing else. -/
def readyLinks (l : Layout V E I M) (i : I) : Bag V E M := ⟨∅, ∅, l.outgoing i⟩

variable (G) in
/-- **The boundary program.** If `l.Room b`, each mark occurs on a boundary link into the home
block, the boundary of each block is connected and the blocks are rooted, then `l.relayCost`
two-block steps lead from the boundary gauges and control values to the values of all boundary
links. -/
theorem relay (h : l.Room b) (hr : l.Readable) (hc : l.Connected)
    {level : I → ℕ} (ht : l.Rooted level) :
    Path (l.Small b) (l.agrees (G := G)) l.relayCost l.loaded l.readyLinks := by
  have h1 := broadcast G h (Y := fun _ ↦ ∅) (fun _ ↦ empty_subset _)
  have h2 := boundary G h
  have h3 := (broadcast G h (Y := l.outgoing) (fun _ ↦ Subset.rfl)).symm
  have h4 := release_controls G h hr
  have h5 := release_vertices G h hc ht
  have he : l.active ∅ = l.readyLinks := by funext i; simp [active, readyLinks]
  rw [he] at h5
  exact ((((h1.trans h2).trans h3).trans h4).trans h5).mono (by unfold relayCost; omega)

variable [DecidableEq E] (l)

/-- The record of the site of `e` during the boundary stage, if `e` is not a pivot: the value `u e`
for an interior link, nothing for a boundary link. -/
def standby (e : E) : Bag V E M :=
  ⟨∅, ∅, if e ∈ l.outer then ∅ else {e}⟩

/-- The records on the sites of the links: the site of the pivot of the block `i` has the record
`Z i`, and every other site has the record `l.standby e`. -/
def place (Z : I → Bag V E M) (e : E) :=
  if l.pivot (l.src e) = e then Z (l.src e) else l.standby e

variable {l}

omit [Fintype I] [DecidableEq I] [Fintype M] in
/-- In a valid layout the pivot of the block `i` has the record `Z i`. -/
theorem Valid.place (h : l.Valid) (Z : I → Bag V E M) (i : I) :
    l.place Z (l.pivot i) = Z i := by simp [Layout.place, h.base]

variable (G) in
/-- The boundary program runs on the sites of the links, with the blocks at their pivots and all
other sites unchanged, at the same cost `l.relayCost`. -/
theorem place_relay (hl : l.Valid) (h : l.Room b) (hr : l.Readable)
    (hc : l.Connected) {level : I → ℕ} (ht : l.Rooted level) :
    l.Route G b l.relayCost (l.place l.loaded) (l.place l.readyLinks) := by
  refine (relay G h hr hc ht).place l.pivot l.place hl.place (fun i j e he ↦ ?_)
  simp [place, he]

end LGT.GaugeSweep.Layout

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Release

/-!
# The cost of the whole computation

The setting is a layout `l : LGT.GaugeSweep.Layout V E I M`: a directed graph with vertices `V`,
links `E` and a root vertex, in which a link may carry a mark `m : M`; a division of the vertices
into blocks `i : I`; a finite set `l.core` of vertices, called boundary vertices here; and one
chosen link for every block, its pivot. For a group `G`, an input `x = (k, c)` consists of a gauge
transformation `k : V → G` with `k root = 1` and of a control value `c m : G` for every mark. The
value of the link `e` is

  `u e = k (src e) * c (mark e) * (k (dst e))⁻¹`   (`LGT.GaugeSweep.Layout.result`),

without the middle factor if `e` has no mark. A link with both ends at boundary vertices is a
boundary link, every other link an interior link. The home block is the block of the root.

The computation of all `u e` has three stages: one gate for each interior link (`l.inner`), the
boundary stage on the pivots of the blocks with `l.relayCost` gates, and one gate for each boundary
link that is not a pivot (`l.remote`), which moves its value to its site. In a valid layout
`|l.inner| + |l.remote| + |I| = |E|`, because each block has exactly one pivot, and with
`l.relayCost = 3 (|I| - 1) + |l.bridges| + |M|` the total is

  `l.cost = |E| + 2 |I| + |l.bridges| + |M| - 3`,

where `l.bridges` are the ordered pairs of different blocks joined by a boundary link.

## Main definitions

* `LGT.GaugeSweep.Layout.cost` — the total number of gates.

## Main results

* `LGT.GaugeSweep.Layout.Valid.cost` — the formula for the total.
* `LGT.GaugeSweep.Layout.finish` — an interior stage is completed to a program for all links.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable [Fintype I] [DecidableEq E]

omit [Fintype M] [DecidableEq I] in
/-- In a valid layout every link is an interior link, a boundary link that is not a pivot, or the
pivot of exactly one block: `|l.inner| + |l.remote| + |I| = |E|`. -/
theorem Valid.outputs (hl : l.Valid) :
    l.inner.card + l.remote.card + Fintype.card I = Fintype.card E := by
  have hh : univ.image l.pivot ⊆ l.outer := by
    intro e he
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    exact l.mem_outer.2 (hl.retained i)
  have ht := card_sdiff_add_card_eq_card hh
  rw [card_image_of_injective _ hl.pivot_inj, card_univ] at ht
  rw [add_assoc, remote, ht, inner, card_compl]
  have := card_le_univ l.outer
  omega

/-- The number of gates of the three stages: interior links, boundary stage, and moving the values
of the boundary links to their sites. -/
def cost (l : Layout V E I M) :=
  l.inner.card + l.relayCost + l.remote.card

/-- In a valid layout `l.cost + 3 = |E| + 2 |I| + |l.bridges| + |M|`. -/
theorem Valid.cost (hl : l.Valid) : l.cost + 3 =
    Fintype.card E + 2 * Fintype.card I + l.bridges.card + Fintype.card M := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.2 ⟨l.home⟩
  have ht := hl.outputs
  unfold Layout.cost relayCost
  omega

variable (G) in
/-- Let a program of cost `|l.inner|` lead from records `F` to the boundary gauges and control
values at the pivots and the values of the interior links at their sites. If the layout is valid,
readable, connected and rooted, `l.Room b` and `b ≥ 1`, then a program of cost `l.cost` leads from
`F` to the value of each link at its site. -/
theorem finish (hl : l.Valid) (h : l.Room b) (hb : 0 < b) (hr : l.Readable)
    (hc : l.Connected) {level : I → ℕ} (ht : l.Rooted level)
    {F : E → Bag V E M} (hp : l.Route G b l.inner.card F (l.place l.loaded)) :
    l.Route G b l.cost F output :=
  (hp.trans (place_relay G hl h hr hc ht)).trans (deliver G hl
    (fun i ↦ h.fits (i := i) (empty_subset _) _ Subset.rfl) hb)

end LGT.GaugeSweep.Layout

end

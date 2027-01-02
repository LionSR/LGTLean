/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Sweep
import LGTLean.Gauge.Sweep.BoundaryStage

/-!
# The complete computation: interior sweep and boundary stage

The setting is a layout `l : LGT.GaugeSweep.Layout V E I M`: a directed graph with vertices `V`,
links `E` and a root vertex, in which a link may carry a mark `m : M`; a division of the vertices
into blocks `i : I`; a finite set `l.core` of vertices, called boundary vertices here; and one
chosen link for every block, its pivot. For a group `G`, an input `x = (k, c)` consists of a gauge
transformation `k : V → G` with `k root = 1` and of a control value `c m : G` for every mark. The
value of the link `e` is

  `u e = k (src e) * c (mark e) * (k (dst e))⁻¹`   (`LGT.GaugeSweep.Layout.result`),

without the middle factor if `e` has no mark. A link with both ends at boundary vertices is a
boundary link, every other link an interior link. The home block is the block of the root.

A timing `t : l.Timing` orders the interior links by a number `t.score`. Each interior vertex `v`
has among its links a strictly first one, `t.down v`, which enters `v`, and a strictly last one,
`t.up v`, which leaves `v`. At the start the site of `t.down v` stores `k v`. The links are then
computed one by one: the site of the pivot of a block is a buffer for the gauges `k v` in use, and
after the links `S` are done it holds the boundary vertices of the block and the vertices `v` with
`t.down v ∈ S` and `t.up v ∉ S`.

A sweep over all interior links costs `|l.inner|` two-site gates, one for each. Afterwards the
values of the interior links are at their own sites, and the buffers hold the gauges at the boundary
vertices and, in the home block, the control values whose mark occurs on a boundary link or on no
link. `LGT.GaugeSweep.Layout.Timing.route` combines the two stages: if the layout is valid,
`t.Width b` and `l.Room b` bound the memory in the two stages by `b ≥ 1`, each mark occurs on a
boundary link that ends in the home block (`l.Readable`), the boundary of each block is connected by
unmarked links (`l.Connected`), the root is a boundary vertex, and each block other than the home
block is entered by an unmarked boundary link from a block of strictly smaller `level`
(`l.Rooted level`), then all link values are computed with at most

  `l.cost = |E| + 2 |I| + |l.bridges| + |M| - 3`

gates (`LGT.GaugeSweep.Layout.Valid.cost`), where `l.bridges` are the ordered pairs of different
blocks joined by a boundary link.

## Main definitions

* `LGT.GaugeSweep.Layout.Timing.frontierEnd` — the buffers after the interior sweep.

## Main results

* `LGT.GaugeSweep.Layout.Timing.sweep` — the interior links cost one gate each.
* `LGT.GaugeSweep.Layout.Timing.route` — the program for all links.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

variable [Fintype M]

omit [Fintype M] in
/-- After all interior links, the buffer of a block holds the gauges of its boundary vertices only.
-/
theorem kept_end (t : l.Timing) (i : I) : t.kept l.inner i = l.bank i := by
  ext v
  by_cases h : v ∈ l.core
  · simp [h]
  simp [h, t.last_inner h]

/-- The buffers of the blocks after the interior sweep: the gauges of the boundary vertices and, in
the home block, the control values of the marks that are still live. -/
def frontierEnd (l : Layout V E I M) := l.buffers (l.central (l.live l.inner)) (fun _ ↦ ∅)

/-- After all interior links, the pivots hold the buffers `frontierEnd l`, each interior link its
value, and all other sites nothing. -/
theorem running_end (t : l.Timing) : t.running l.inner = l.place (frontierEnd l) := by
  funext e
  rw [running, place]
  split
  · simp only [frontierEnd, buffers, buffer, kept_end]
  by_cases he : l.OnCore e
  · simp [he, seed, t.raw_empty he, standby]
  simp [he, standby, output]

variable (G)

/-- **The interior sweep.** For a valid layout with `t.Width b` and `b ≥ 1`, a program with
`|l.inner|` two-site gates computes the values of all interior links. -/
theorem sweep (hl : l.Valid) (hw : t.Width b) (hb : 0 < b) :
    l.Route G b l.inner.card (t.running ∅) (l.place (frontierEnd l)) := by
  rw [← t.running_end]
  exact .ordered l.inner t.score t.running (fun e he S hn hp hr ↦
    Next.gate G ⟨he, hn, hp, hr⟩ hl hw hb)

/-- **The program for all links.** For a valid layout, under the hypotheses on memory (`l.Room b`,
`t.Width b`, `b ≥ 1`) and on the boundary (`l.Readable`, `l.Connected`, `l.Rooted level`), a program
of cost at most `l.cost` leads from the initial records, in which each gauge is stored at one site
and the control values at the pivot of the home block, to the value `u e` at the site of every link
`e`. -/
theorem route [Fintype I] (hl : l.Valid) (h : l.Room b) (hw : t.Width b)
    (hb : 0 < b) (hr : l.Readable) (hc : l.Connected)
    {level : I → ℕ} (ht : l.Rooted level) :
    l.Route G b l.cost (t.running ∅) output :=
  finish G hl h hb hr hc ht (by
    have he : l.live l.inner = univ := by
      refine eq_univ_iff_forall.2 fun m ↦ ?_
      obtain ⟨e, he, hm, _⟩ := hr m
      exact live_before hm (fun hi ↦ l.mem_inner.1 hi he)
    simpa only [frontierEnd, he, loaded] using sweep G hl hw hb)

end LGT.GaugeSweep.Layout.Timing

end

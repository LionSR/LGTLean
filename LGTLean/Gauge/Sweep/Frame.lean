/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.JointRelease
import LGTLean.Gauge.Sweep.Flow
import LGTLean.Gauge.Sweep.Prepare

/-!
# A boundary program with one step for each pair of blocks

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

The ordered pairs of blocks joined by a boundary link are divided into two disjoint sets. In the
steps for the pairs in `S` the links are computed while the control values, at first in the home
block, move through the blocks and finally disappear (`LGT.GaugeSweep.Layout.Flow`). The other
pairs consist of a parent and its child in a tree of blocks (`LGT.GaugeSweep.Layout.Tree`); their
steps compute the remaining links and remove the boundary gauges. No pair is used twice, so that
the boundary stage costs `n + (|I| - 1)`, `n` the cost of the first part.
`LGT.GaugeSweep.Layout.route_of_boundary` combines any boundary program with the sweep over the
interior links and with the transport of the boundary links to their sites.

## Main results

* `LGT.GaugeSweep.Layout.open_frame` — links inside the blocks are computed freely.
* `LGT.GaugeSweep.Layout.Flow.close` — the boundary program in two parts.
* `LGT.GaugeSweep.Layout.route_of_boundary` — a boundary program of cost `k` gives a program for
  all links of cost `|l.inner| + k + |l.remote|`.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable {C D : M → I → Prop} {z : I × I} {S T : Finset (I × I)} {m : M}

/-- If no block stores a control value, the record of each block consists of its boundary gauges
and the links already computed. -/
theorem frame_empty (l : Layout V E I M) (S : Finset (I × I)) :
    l.frame S emptyPacket = l.buffers (fun _ ↦ ∅) (l.ready S) := by
  classical
  unfold frame
  apply congrArg (fun C ↦ l.buffers C (l.ready S))
  funext i
  exact eq_empty_of_forall_notMem fun _ h ↦ (mem_filter.1 h).2

omit [Fintype E] in
/-- The control values stored in the home block only, in two notations. -/
theorem home_controls (l : Layout V E I M) (i : I) (m : M) :
    m ∈ l.central univ i ↔ l.atHome m i := by
  by_cases h : i = l.home <;> simp [central, atHome, h]

variable (G)

/-- If no boundary link with both ends in the same block is marked, then the values of these links
are functions of the boundary gauges of their block and are computed at no cost. -/
theorem open_frame [Finite I] (h : l.Room b) (hlocal : ∀ e, l.OnCore e → l.src e = l.dst e →
    l.mark e = none) :
    Path (l.Small b) (l.agrees (G := G)) 0 l.loaded (l.frame ∅ l.atHome) := by
  refine .free (h.buffers (fun _ ↦ empty_subset _) _) (h.frame _ _) (fun i x y ↦ ?_)
  rw [frame_iff]
  refine ⟨fun ha ↦ ⟨ha.1, fun m hm ↦ ha.2.1 _ ((l.home_controls _ _).2 hm), ?_⟩,
    fun ha ↦ ⟨ha.1, fun m hm ↦ ha.2.1 _ ((l.home_controls _ _).1 hm),
      fun e he ↦ (notMem_empty _ he).elim⟩⟩
  intro e he
  obtain ⟨hh, ht⟩ := mem_filter.1 he
  have hd := (ht.resolve_right (notMem_empty _)).symm
  obtain ⟨he, hs⟩ := l.mem_outgoing.1 hh
  simp only [result, initial, hlocal _ he (hs.trans hd.symm),
    ha.1 _ (l.mem_bank.2 ⟨he.1, hs⟩), ha.1 _ (l.mem_bank.2 ⟨he.2, hd⟩)]

variable [Fintype I]

/-- Let a flow of cost `n` over the pairs in `S` take the control values from the home block to
nowhere, let `p` be a tree of blocks, and let `S` and the pairs of `p` be disjoint and contain
together all pairs of different blocks joined by a boundary link. Assume that `l.Room b`, that the
root is a boundary vertex, that the boundary of each block is connected, and that no boundary link
inside a block is marked. Then a program of cost `n + |p.reserved|` leads from the boundary gauges
and control values to the values of all boundary links. -/
theorem Flow.close {n : ℕ} (hf : l.Flow n S l.atHome emptyPacket) (p : l.Tree)
    (h : l.Room b) (hr : l.root ∈ l.core) (hc : l.Connected)
    (hlocal : ∀ e, l.OnCore e → l.src e = l.dst e → l.mark e = none)
    (hd : Disjoint S p.reserved) (hcov : l.bridges ⊆ S ∪ p.reserved) :
    Path (l.Small b) (l.agrees (G := G)) (n + p.reserved.card) l.loaded l.readyLinks := by
  have hp := hf G h ∅
  rw [empty_union, frame_empty] at hp
  have ht := p.finish G h hc hr hcov
  have he : (S ∪ p.reserved) \ p.reserved = S := by
    ext a
    rw [mem_sdiff, mem_union]
    exact ⟨fun h ↦ h.1.resolve_right h.2, fun h ↦ ⟨.inl h, disjoint_left.1 hd h⟩⟩
  rw [he] at ht
  simpa only [zero_add] using ((open_frame G h hlocal).trans hp).trans ht

variable [Fintype V] [DecidableEq V] [DecidableEq E] {t : l.Timing}

/-- Given a program of cost `k` on the blocks that leads from the boundary gauges and control
values to the values of the boundary links, a program of cost `|l.inner| + k + |l.remote|` computes
the values of all links. The layout is valid, each mark occurs on a boundary link into the home
block, and `t.Width b`, `l.Room b`, `b ≥ 1` bound the memory. The cost is `|E| - |I| + k` by
`LGT.GaugeSweep.Layout.Valid.outputs`. -/
theorem route_of_boundary {k : ℕ} (hl : l.Valid) (hw : t.Width b)
    (hb : 0 < b) (h : l.Room b) (hr : l.Readable)
    (hp : Path (l.Small b) (l.agrees (G := G)) k l.loaded l.readyLinks) :
    l.Route G b (l.inner.card + k + l.remote.card) (t.running ∅) output := by
  have hh : l.Route G b k (l.place l.loaded) (l.place l.readyLinks) := by
    refine hp.place l.pivot l.place hl.place (fun i j e he ↦ ?_)
    simp [place, he]
  have hs := Timing.sweep G hl hw hb
  have he : l.live l.inner = univ := by
    refine eq_univ_iff_forall.2 fun m ↦ ?_
    obtain ⟨e, he, hm, _⟩ := hr m
    exact live_before hm (fun hi ↦ l.mem_inner.1 hi he)
  have ha : Timing.frontierEnd l = l.loaded := by rw [Timing.frontierEnd, he, loaded]
  rw [ha] at hs
  exact (hs.trans hh).trans (deliver G hl
    (fun i ↦ h.fits (i := i) (empty_subset _) _ Subset.rfl) hb)

end LGT.GaugeSweep.Layout

end

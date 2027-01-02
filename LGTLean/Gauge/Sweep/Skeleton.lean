/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Copy

/-!
# Computing all boundary links from one block to another in one step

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
elements (`LGT.GaugeSweep.Layout.Small`). In this file the sites are the blocks.

Suppose that each block stores the gauges at its boundary vertices and all control values. The
values of all boundary links from the block `i` to the block `j` are functions of the records of
`i` and `j`, so that one step on the two blocks stores them in `i` and leaves `j` unchanged. Links
inside a block cost nothing. Hence the values of all boundary links are obtained at a cost equal to
the number of ordered pairs `(i, j)`, `i ≠ j`, with a boundary link from `i` to `j`, however many
links join the two blocks. The memory bound is `l.Room b`, which counts the boundary vertices of a
block, the marks and the links that leave it.

## Main definitions

* `LGT.GaugeSweep.Layout.bridges` — the ordered pairs of different blocks joined by a link.
* `LGT.GaugeSweep.Layout.ready` — the links computed after the steps for a set of pairs.

## Main results

* `LGT.GaugeSweep.Layout.boundary` — all boundary links cost one step for each pair of blocks.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable (l)

/-- The ordered pairs `(i, j)` of different blocks with a boundary link from `i` to `j`. -/
def bridges := l.pairs.filter fun z ↦ z.1 ≠ z.2

/-- The boundary links from the block `i` whose values are known after the steps for the pairs in
`S`: those that end in `i` and those that end in a block `j` with `(i, j) ∈ S`. -/
def ready (S : Finset (I × I)) (i : I) :=
  (l.outgoing i).filter fun e ↦ i = l.dst e ∨ (i, l.dst e) ∈ S

omit [Fintype M] in
theorem ready_sub (S : Finset (I × I)) (i : I) : l.ready S i ⊆ l.outgoing i :=
  filter_subset ..

omit [Fintype M] in
/-- After the steps for all pairs, each block knows the values of all boundary links that start in
it. -/
theorem ready_full : l.ready l.bridges = l.outgoing := by
  funext i
  refine Subset.antisymm (filter_subset ..) (fun e he ↦ mem_filter.2 ⟨he, ?_⟩)
  obtain ⟨h, hi⟩ := l.mem_outgoing.1 he
  rw [← hi]
  exact or_iff_not_imp_left.2 fun hn ↦ mem_filter.2 ⟨l.mem_pairs h, hn⟩

variable {l} {Y : I → Finset E}

private theorem generate {x y : l.Input G}
    (hi : l.agrees (l.buffers (fun _ ↦ univ) Y i) x y)
    (hj : l.agrees (l.buffers (fun _ ↦ univ) Y j) x y)
    (he : e ∈ l.outgoing i) (ht : l.dst e = j) : l.result x e = l.result y e := by
  obtain ⟨⟨hs, hd⟩, hi'⟩ := l.mem_outgoing.1 he
  have hm : l.initial x e = l.initial y e := by
    unfold initial
    cases l.mark e with
    | none => rfl
    | some m => exact hi.2.1 _ (mem_univ m)
  rw [result, result, hi.1 _ (l.mem_bank.2 ⟨hs, hi'⟩), hj.1 _ (l.mem_bank.2 ⟨hd, ht⟩), hm]

variable (G)

private theorem start [Finite I] (h : l.Room b) :
    Path (l.Small b) (l.agrees (G := G)) 0 (l.buffers (fun _ ↦ univ) (fun _ ↦ ∅))
      (l.buffers (fun _ ↦ univ) (l.ready ∅)) := by
  refine .free (h.buffers (fun _ ↦ empty_subset _) _) (h.buffers (l.ready_sub ∅) _)
    (fun i x y ↦ ⟨fun hi ↦ ⟨hi.1, hi.2.1, fun e he ↦ ?_⟩,
      fun hi ↦ ⟨hi.1, hi.2.1, fun e he ↦ False.elim (notMem_empty e he)⟩⟩)
  have ht := mem_filter.1 (show e ∈ l.ready ∅ i from he)
  exact generate hi hi ht.1 (ht.2.resolve_right (notMem_empty _)).symm

private theorem join (h : l.Room b) (S : Finset (I × I)) (i j : I) :
    Path (l.Small b) (l.agrees (G := G)) 1 (l.buffers (fun _ ↦ univ) (l.ready S))
      (l.buffers (fun _ ↦ univ) (l.ready (insert (i, j) S))) := by
  refine .refine i j ⟨h.buffers (l.ready_sub _) _ _, h.buffers (l.ready_sub _) _ _⟩
    (h.buffers (l.ready_sub _) _ _) (fun k hk ↦ ?_) (fun x y hi ↦ ?_)
    (fun x y hi hj ↦ ?_)
  · simp [buffers, ready, hk]
  · refine ⟨hi.1, hi.2.1, fun e he ↦ hi.2.2 e ?_⟩
    obtain ⟨ha, hb⟩ := mem_filter.1 (show e ∈ l.ready S i from he)
    exact mem_filter.2 ⟨ha, hb.imp_right fun h ↦ mem_insert_of_mem h⟩
  refine ⟨hi.1, hi.2.1, fun e he ↦ ?_⟩
  have ht := mem_filter.1 (show e ∈ l.ready (insert (i, j) S) i from he)
  rcases ht.2 with ht' | ht'
  · exact generate hi hi ht.1 ht'.symm
  rcases mem_insert.1 ht' with hj' | hs
  · exact generate hi hj ht.1 (Prod.mk.inj hj').2
  exact hi.2.2 e (mem_filter.2 ⟨ht.1, Or.inr hs⟩)

/-- If each block stores the gauges at its boundary vertices and all control values, then the
values of all boundary links are computed, each in the block where the link starts, in
`|l.bridges|` two-block steps. -/
theorem boundary [Finite I] (h : l.Room b) :
    Path (l.Small b) (l.agrees (G := G)) l.bridges.card
      (l.buffers (fun _ ↦ univ) (fun _ ↦ ∅)) (l.buffers (fun _ ↦ univ) l.outgoing) := by
  have hh := Path.batch l.bridges (fun S ↦ l.buffers (fun _ ↦ univ) (l.ready S))
    (fun i _ S _ _ ↦ join G h S i.1 i.2)
  rw [ready_full] at hh
  simpa only [Nat.zero_add] using (start G h).trans hh

end LGT.GaugeSweep.Layout

end

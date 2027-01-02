/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Relay

/-!
# A tree of blocks for removing the boundary gauges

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

A tree `p : l.Tree` gives each block `i` other than the home block a parent block of smaller
height, such that there is a boundary link from the parent to `i` and no such link is marked. For
the pairs `(parent i, i)` a single step can compute the links from the parent to `i` and remove the
gauges stored in `i`. This file has the records for that step, read backwards in time. In
`p.state S` the home block and the blocks in `S` have their boundary gauges, the other blocks have
none, and the links from a parent to a child in `S` have not been computed. The lemmas describe
what the records of `p.state S` and `p.state (S ∪ {j})` determine; the step itself is in
`LGT.GaugeSweep.Layout.Tree.activate`.

## Main definitions

* `LGT.GaugeSweep.Layout.Tree` — parents in the graph of the blocks.
* `LGT.GaugeSweep.Layout.Tree.reserved` — the pairs of a parent and its child.
* `LGT.GaugeSweep.Layout.Tree.state` — the records after the blocks in `S` got their gauges back.

## Main results

* `LGT.GaugeSweep.Layout.Tree.size` — there are `|I| - 1` pairs.
* `LGT.GaugeSweep.Layout.Tree.restore` — the gauges at a child determine the links from its parent.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

/-- A spanning tree of the blocks with the home block as its root, in which each block is entered
from its parent by boundary links, none of them marked. -/
structure Tree (l : Layout V E I M) where
  /-- The parent of a block. Its value at the home block is not used. -/
  parent : I → I
  /-- A height of the blocks that decreases from a block to its parent. -/
  height : I → ℕ
  /-- The parent of a block other than the home block has a smaller height. -/
  lower : ∀ i ≠ l.home, height (parent i) < height i
  /-- A boundary link leads from the parent of `i` to `i`. -/
  anchor : ∀ i ≠ l.home, ∃ e, l.OnCore e ∧ l.src e = parent i ∧ l.dst e = i
  /-- No boundary link from the parent of `i` to `i` is marked. -/
  plain : ∀ i ≠ l.home, ∀ e, l.OnCore e → l.src e = parent i → l.dst e = i → l.mark e = none

namespace Tree

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}
variable {p : l.Tree} {S : Finset I} {x y : l.Input G}

omit [Fintype E] [Fintype M] [DecidableEq I] in
/-- A block other than the home block is not its own parent. -/
theorem ne (p : l.Tree) (h : i ≠ l.home) : p.parent i ≠ i := by
  intro he
  have hh := p.lower i h
  rw [he] at hh
  exact (lt_irrefl _ hh)

variable (p)

/-- The pairs `(parent i, i)` for the blocks `i` other than the home block. -/
def reserved [Fintype I] : Finset (I × I) :=
  (univ.erase l.home).image fun i ↦ (p.parent i, i)

omit [Fintype E] [Fintype M] in
theorem mem_reserved [Fintype I] :
    (i, j) ∈ p.reserved ↔ j ≠ l.home ∧ p.parent j = i := by simp [reserved]

omit [Fintype E] [Fintype M] in
/-- There are `|I| - 1` pairs of a parent and its child. -/
theorem size [Fintype I] : p.reserved.card = Fintype.card I - 1 := by
  rw [reserved, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
    card_erase_of_mem (mem_univ _), card_univ]

/-- The boundary links that start in the block `i`, without those to a child of `i` in `S`. -/
def retained (S : Finset I) (i : I) :=
  (l.outgoing i).filter fun e ↦ ¬(l.dst e ∈ S ∧ p.parent (l.dst e) = i)

omit [Fintype M] in
theorem mem_retained : e ∈ p.retained S i ↔
    e ∈ l.outgoing i ∧ ¬(l.dst e ∈ S ∧ p.parent (l.dst e) = i) :=
  mem_filter

/-- The records after the blocks in `S` got their gauges back. The blocks in `S` and the home block
store the gauges at their boundary vertices, and each block stores the values of the boundary links
that start in it, except those to its children in `S`. -/
def state (S : Finset I) (i : I) : Bag V E M :=
  ⟨if i ∈ insert l.home S then l.bank i else ∅, ∅, p.retained S i⟩

omit [Fintype M] in
/-- With `S` empty, all link values are known and only the home block has its gauges. -/
theorem start : p.state ∅ = l.active {l.home} := by
  funext i
  simp [state, active, retained]

/-- Under `l.Room b`, these records are determined by `b` group elements per block. -/
theorem fits (h : l.Room b) (S : Finset I) (i : I) : l.Small b (p.state S i) := by
  apply h.fits (i := i) _ _ (filter_subset ..)
  split
  exacts [Subset.rfl, empty_subset _]

variable {p}

omit [Fintype M] in
/-- The links inside a block are never removed. -/
theorem internal (hs : l.home ∉ S) (he : e ∈ l.outgoing i) (hd : l.dst e = i) :
    e ∈ p.retained S i :=
  p.mem_retained.2 ⟨he, fun hh ↦ p.ne (fun h ↦ hs (h ▸ hh.1)) (hh.2.trans hd.symm)⟩

omit [Fintype M] in
/-- If the boundary of each block is connected, then the record of the block `i` and the gauge at
one of its boundary vertices determine the gauges at all of them. -/
theorem recover (hs : l.home ∉ S) (hc : l.Connected)
    (hi : l.agrees (p.state S i) x y)
    (hv : ∃ v ∈ l.bank i, x.1.val v = y.1.val v) (v : V) (hv' : v ∈ l.bank i) :
    x.1.val v = y.1.val v :=
  hc i (fun v ↦ x.1.val v = y.1.val v) hv
    (fun e he hd hm ↦ result_iff hm (hi.2.2 e (internal hs he hd))) v hv'

omit [Fintype M] in
/-- Two inputs with the same record in the home block or in a block of `S` have the same gauges at
its boundary vertices. -/
theorem gauges (hi : l.agrees (p.state S i) x y) (hs : i ∈ insert l.home S) :
    ∀ v ∈ l.bank i, x.1.val v = y.1.val v :=
  fun v hv ↦ hi.1 v (by simpa only [state, ite_eq_left hs] using hv)

omit [Fintype M] in
/-- Adding the block `j` to `S` removes from the record of `i` the links from `i` to `j` if `i` is
the parent of `j`, and nothing else. -/
theorem step_kept (p : l.Tree) :
    e ∈ p.retained (insert j S) i ↔
      e ∈ p.retained S i ∧ ¬(l.dst e = j ∧ p.parent j = i) := by
  simp only [mem_retained, mem_insert]
  grind

omit [Fintype M] in
/-- Adding the block `j` to `S` changes only the records of `j` and of its parent. -/
theorem fixed (p : l.Tree) (hi : i ≠ j) (hp : i ≠ p.parent j) :
    p.state S i = p.state (insert j S) i := by
  have he : p.retained S i = p.retained (insert j S) i := by
    ext
    simp [step_kept, Ne.symm hp]
  simp [state, hi, he]

omit [Fintype M] in
/-- The record of the block `i` after `j` is added to `S` is determined by the record before and
the gauges at the boundary vertices of `i`. -/
theorem gain (hi : l.agrees (p.state S i) x y)
    (hv : ∀ v ∈ l.bank i, x.1.val v = y.1.val v) :
    l.agrees (p.state (insert j S) i) x y := by
  refine ⟨fun v h ↦ hv v ?_, hi.2.1, fun e he ↦ hi.2.2 e (p.step_kept.1 he).1⟩
  simp only [state] at h
  split at h
  exacts [h, (notMem_empty _ h).elim]

omit [Fintype M] in
/-- Let the parent of `j ≠ home` be the home block or in `S`. The record of a block for `S` is
determined by its record for `S ∪ {j}` and the gauges at the boundary vertices of `j`: the links
from the parent to `j` are unmarked, and the gauges at both ends are known. -/
theorem restore (hj : j ≠ l.home) (hp : p.parent j ∈ insert l.home S)
    (hi : l.agrees (p.state (insert j S) i) x y)
    (hv : ∀ v ∈ l.bank j, x.1.val v = y.1.val v) :
    l.agrees (p.state S i) x y := by
  refine ⟨fun v h ↦ hi.1 v ?_, hi.2.1, fun e he ↦ ?_⟩
  · simp only [state, mem_insert] at h ⊢
    split_ifs at h ⊢ <;> grind
  by_cases hd : l.dst e = j ∧ p.parent j = i
  · obtain ⟨⟨ha, hb⟩, hs⟩ := l.mem_outgoing.1 (p.mem_retained.1 he).1
    have hm := p.plain j hj e ⟨ha, hb⟩ (hs.trans hd.2.symm) hd.1
    have hh : i ∈ insert l.home (insert j S) → x.1.val (l.graph.src e) = y.1.val (l.graph.src e) :=
      fun h ↦ gauges hi h _ (l.mem_bank.2 ⟨ha, hs⟩)
    have ht : i ∈ insert l.home (insert j S) := by
      rw [← hd.2, insert_comm]
      exact mem_insert_of_mem hp
    simp only [result, initial, hm, hh ht, hv _ (l.mem_bank.2 ⟨hb, hd.1⟩)]
  exact hi.2.2 e (p.step_kept.2 ⟨he, hd⟩)

end Tree

end LGT.GaugeSweep.Layout

end

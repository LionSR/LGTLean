/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.TreeEdges

/-!
# Computing links and removing gauges in the same step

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

A tree `p : l.Tree` gives each block other than the home block a parent, joined to it by unmarked
boundary links. Suppose that the links of all pairs of blocks have been computed, except those from
a parent to its child, and that each block has its boundary gauges. Then `|I| - 1` steps, one for
each child, compute the remaining links and remove all gauges. In the step for the child `j` its
parent still has its gauges and computes the links to `j`, while `j` drops its gauges. Nothing is
lost: the gauges of the parent and the value of one link to `j` determine the gauge at one boundary
vertex of `j`, and the links inside `j` determine the others, if the boundary of `j` is connected.
Children are treated before their parents.

## Main results

* `LGT.GaugeSweep.Layout.Tree.child_gauges` — the gauges at a child are determined.
* `LGT.GaugeSweep.Layout.Tree.activate` — the step for one child, read backwards.
* `LGT.GaugeSweep.Layout.Tree.finish` — all steps, at cost `|I| - 1`.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Tree

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable {p : l.Tree} {S : Finset I} {x y : l.Input G}

omit [Fintype M] in
/-- Let the parent of `j` be the home block or in `S`, and let `j ∉ S` be different from the home
block. If the boundary of each block is connected, the records `p.state S` of the parent and of `j`
determine the gauges at the boundary vertices of `j`. -/
theorem child_gauges (hc : l.Connected) (hs : l.home ∉ S)
    (hj : j ≠ l.home) (hn : j ∉ S) (hp : p.parent j ∈ insert l.home S)
    (hi : l.agrees (p.state S (p.parent j)) x y) (ht : l.agrees (p.state S j) x y) :
    ∀ v ∈ l.bank j, x.1.val v = y.1.val v := by
  obtain ⟨e, he, h1, h2⟩ := p.anchor j hj
  have hm := p.plain j hj e he h1 h2
  have hr : e ∈ p.retained S (p.parent j) :=
    p.mem_retained.2 ⟨l.mem_outgoing.2 ⟨he, h1⟩, fun h ↦ hn (h2 ▸ h.1)⟩
  have hd := (result_iff hm (hi.2.2 _ hr)).1 (gauges hi hp _ (l.mem_bank.2 ⟨he.1, h1⟩))
  exact recover hs hc ht ⟨_, l.mem_bank.2 ⟨he.2, h2⟩, hd⟩

variable (G)

/-- Read backwards in time: one step on the block `j` and its parent, which has its gauges,
restores the gauges of `j` and removes the values of the links from the parent to `j`. -/
theorem activate (h : l.Room b) (hc : l.Connected) (hs : l.home ∉ S)
    (hj : j ≠ l.home) (hn : j ∉ S) (hp : p.parent j ∈ insert l.home S) :
    Path (l.Small b) (l.agrees (G := G)) 1 (p.state S) (p.state (insert j S)) := by
  refine .change j (p.parent j) ⟨p.fits h _ _, p.fits h _ _⟩
    ⟨p.fits h _ _, p.fits h _ _⟩ (fun _ h1 h2 ↦ p.fixed h1 h2) (fun x y ↦ ?_)
  constructor
  · rintro ⟨ht, hi⟩
    exact ⟨gain ht (child_gauges hc hs hj hn hp hi ht), gain hi (gauges hi hp)⟩
  rintro ⟨ht, hi⟩
  have hv := gauges ht (mem_insert_of_mem (mem_insert_self ..))
  exact ⟨restore hj hp ht hv, restore hj hp hi hv⟩

variable [Fintype I]

omit [Fintype M] in
/-- When all blocks have their gauges back, the stored links are those of all pairs of blocks
except the pairs of a parent and its child; here `D` is any set of pairs that contains all pairs of
different blocks joined by a link. -/
theorem final_state (p : l.Tree) {D : Finset (I × I)} (hd : l.bridges ⊆ D) :
    p.state (univ.erase l.home) = l.buffers (fun _ ↦ ∅) (l.ready (D \ p.reserved)) := by
  funext a
  have hh : p.retained (univ.erase l.home) a = l.ready (D \ p.reserved) a := by
    ext e
    simp only [mem_retained, ready, mem_filter, mem_sdiff, p.mem_reserved, mem_erase,
      mem_univ, and_true]
    refine and_congr_right fun he ↦ ?_
    obtain ⟨he, hs⟩ := l.mem_outgoing.1 he
    by_cases ha : a = l.dst e
    · have hn : ¬ (l.dst e ≠ l.home ∧ p.parent (l.dst e) = a) :=
        fun h ↦ p.ne h.1 (h.2.trans ha)
      simp [ha, ha ▸ hn]
    have hb : (a, l.dst e) ∈ D := hd (mem_filter.2 ⟨hs ▸ l.mem_pairs he, ha⟩)
    simp [hb, ha]
  simp [state, insert_erase (mem_univ _), buffers, hh]

/-- **Removal of the boundary gauges.** Let `D` contain all ordered pairs of different blocks
joined by a boundary link, and let the links of the pairs in `D`, except those from a parent to its
child, be known. If `l.Room b`, the boundary of each block is connected and the root is a boundary
vertex, then one step for each pair of a parent and its child computes the remaining links and
removes the gauges of all blocks. -/
theorem finish (p : l.Tree) (h : l.Room b) (hc : l.Connected) (hr : l.root ∈ l.core)
    {D : Finset (I × I)} (hd : l.bridges ⊆ D) :
    Path (l.Small b) (l.agrees (G := G)) p.reserved.card
      (l.buffers (fun _ ↦ ∅) (l.ready (D \ p.reserved))) l.readyLinks := by
  have hh : Path (l.Small b) (l.agrees (G := G)) (univ.erase l.home).card
      (p.state ∅) (p.state (univ.erase l.home)) := by
    refine .ordered _ p.height p.state (fun j hj S hn hs hp ↦ ?_)
    have hu := (mem_erase.1 hj).1
    have hv : l.home ∉ S := fun he ↦ (mem_erase.1 (hs.1 he)).1 rfl
    refine activate G h hc hv hu hn ?_
    by_cases ho : p.parent j = l.home
    · exact mem_insert.2 (.inl ho)
    exact mem_insert_of_mem (hp _ (mem_erase.2 ⟨ho, mem_univ _⟩) (p.lower _ hu))
  rw [p.start, p.final_state hd, card_erase_of_mem (mem_univ _), card_univ] at hh
  have he : l.active ∅ = l.readyLinks := by funext i; simp [active, readyLinks]
  have ha := activate_home G h hc hr
  rw [he] at ha
  simpa only [p.size, Nat.add_zero] using hh.symm.trans ha.symm

end LGT.GaugeSweep.Layout.Tree

end

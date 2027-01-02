/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Relay

/-!
# Moving the values of the boundary links to their sites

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
elements (`LGT.GaugeSweep.Layout.Small`). In this file there is one site for each link.

Let the layout be valid (`LGT.GaugeSweep.Layout.Valid`); in particular the pivot of each block is a
boundary link that starts in it. After the boundary stage, the pivot of each block stores the values
of all boundary links that start in the block, the sites of the other boundary links are empty, and
the site of an interior link stores its value. One two-site gate moves one value from the pivot to
its own site. The last value remaining at a pivot is that of the pivot itself. The cost is therefore
at most the number `|l.remote|` of boundary links that are not pivots, and nothing else is left in
the memory.

## Main definitions

* `LGT.GaugeSweep.Layout.output` — the final record of a site, the value of its link.
* `LGT.GaugeSweep.Layout.issue` — the records after the links of `U` have been moved.

## Main results

* `LGT.GaugeSweep.Layout.deliver` — all values are moved with at most `|l.remote|` gates.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable [Fintype I] [DecidableEq E] (l)

/-- The final record of the site of `e`: the value `u e`, and nothing else. -/
def output (e : E) : Bag V E M := ⟨∅, ∅, {e}⟩

/-- The records after the values of the links in `U` have been moved to their sites. The pivot of a
block has the values of the boundary links that start in the block and are not in `U`. The site of
any other link has the value of this link if the link is in `U` or an interior link, and nothing
otherwise. -/
def issue (U : Finset E) (e : E) : Bag V E M :=
  if l.pivot (l.src e) = e then ⟨∅, ∅, l.outgoing (l.src e) \ U⟩
  else if e ∈ U then output e else l.standby e

variable {l}

omit [Fintype M] [Fintype I] in
/-- Before the first move, the pivots hold the values of all boundary links. -/
theorem issue_empty : l.issue ∅ = l.place l.readyLinks := by
  funext e
  simp [issue, place, readyLinks]

omit [Fintype M] in
/-- After all boundary links other than the pivots have been moved, each site holds the value of
its own link. -/
theorem Valid.issue_full (hl : l.Valid) : l.issue l.remote = output := by
  funext e
  by_cases hp : l.IsPivot e
  · have hr : l.outgoing (l.src e) \ l.remote = {e} := by
      ext f
      rw [mem_sdiff, mem_outgoing, hl.mem_remote, mem_singleton]
      constructor
      · rintro ⟨⟨hf, h⟩, hn⟩
        have hp' : l.IsPivot f := Classical.byContradiction fun hh ↦ hn ⟨hf, hh⟩
        exact hp'.symm.trans ((congrArg l.pivot h).trans hp)
      rintro rfl
      exact ⟨⟨hl.onCore hp, rfl⟩, fun h ↦ h.2 hp⟩
    rw [issue, ite_eq_left (show l.pivot (l.src e) = e from hp), hr]
    rfl
  rw [issue, ite_eq_right (show l.pivot (l.src e) ≠ e from hp)]
  by_cases hc : l.OnCore e <;> simp [hl.mem_remote, hc, hp, standby, output]

omit [Fintype M] [Fintype I] in
private theorem issue_fits (h : ∀ j, l.Small b (l.readyLinks j))
    (hb : 0 < b) (U : Finset E) (e : E) :
    l.Small b (l.issue U e) := by
  rw [issue]
  split
  · obtain ⟨a, ha, he⟩ := h (l.src e)
    exact ⟨a, ha, fun x y hh ↦ ⟨(he x y hh).1, (he x y hh).2.1,
      fun f hf ↦ (he x y hh).2.2 f (mem_sdiff.1 hf).1⟩⟩
  apply l.small
  unfold standby output Bag.fits
  split_ifs <;> simp [show 1 ≤ b from hb]

omit [Fintype M] [Fintype I] in
private theorem issue_fix (U : Finset E) (e f : E) (h1 : f ≠ e) (h2 : f ≠ l.pivot (l.src e)) :
    l.issue U f = l.issue (insert e U) f := by
  simp only [issue, mem_insert, h1, false_or]
  split
  · rename_i hf
    have he : e ∉ l.outgoing (l.src f) :=
      fun h ↦ h2 (hf.symm.trans (congrArg l.pivot (l.mem_outgoing.1 h).2.symm))
    have ht : l.outgoing (l.src f) \ U = l.outgoing (l.src f) \ insert e U := by
      ext a
      by_cases ha : a = e <;> simp [ha, he]
    rw [ht]
  rfl


variable (G)

omit [Fintype M] in
private theorem issue_one (hl : l.Valid) (h : ∀ j, l.Small b (l.readyLinks j))
    (hb : 0 < b) (he : e ∈ l.remote)
    (U : Finset E) (hu : e ∉ U) : l.Route G b 1 (l.issue U) (l.issue (insert e U)) := by
  have hc := (hl.mem_remote.1 he).1
  have hp : l.pivot (l.src e) ≠ e := (hl.mem_remote.1 he).2
  have ha : l.issue U e = ⟨∅, ∅, ∅⟩ := by simp [issue, hp, hu, standby, hc]
  have hh : l.issue (insert e U) e = output e := by simp [issue, hp]
  have hf (T : Finset E) :
      l.issue T (l.pivot (l.src e)) = ⟨∅, ∅, l.outgoing (l.src e) \ T⟩ := by
    simp [issue, hl.base]
  refine .change e (l.pivot (l.src e)) ⟨issue_fits h hb _ _, issue_fits h hb _ _⟩
    ⟨issue_fits h hb _ _, issue_fits h hb _ _⟩ (issue_fix U e) (fun x y ↦ ?_)
  rw [ha, hh, hf, hf]
  simp only [agrees, output, notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    mem_singleton, forall_eq, mem_sdiff, mem_insert]
  have he' : e ∈ l.outgoing (l.src e) := l.mem_outgoing.2 ⟨hc, rfl⟩
  grind

omit [Fintype M] in
/-- In a valid layout in which the values of the boundary links from any block are determined by
`b ≥ 1` group elements, at most `|l.remote|` two-site gates move the value of each boundary link
from the pivot of its block to its own site. -/
theorem deliver (hl : l.Valid) (h : ∀ j, l.Small b (l.readyLinks j)) (hb : 0 < b) :
    l.Route G b l.remote.card (l.place l.readyLinks) output := by
  have hh := Path.batch l.remote l.issue (fun _ he U _ hu ↦ issue_one G hl h hb he U hu)
  rwa [issue_empty, hl.issue_full] at hh

end LGT.GaugeSweep.Layout

end

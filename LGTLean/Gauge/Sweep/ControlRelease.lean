/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Skeleton

/-!
# Removing the control values from the home block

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

Suppose that each block stores the gauges at its boundary vertices and the values of the boundary
links that start in it, and that the home block stores the control values besides. If each mark `m`
occurs on a boundary link `e` that ends in the home block (`LGT.GaugeSweep.Layout.Readable`), then
`c m` is determined by the gauges at the two ends of `e` and by `u e`, which are stored in the home
block and in the block where `e` starts. One step on these two blocks therefore removes `c m`, and
`|M|` steps remove all control values.

## Main definitions

* `LGT.GaugeSweep.Layout.Readable` — each mark occurs on a boundary link into the home block.

## Main results

* `LGT.GaugeSweep.Layout.release_controls` — the control values are removed in `|M|` steps.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

/-- Each mark occurs on a boundary link that ends in the home block. -/
def Readable (l : Layout V E I M) : Prop :=
  ∀ m, ∃ e, l.OnCore e ∧ l.mark e = some m ∧ l.dst e = l.home

variable (G)

private theorem revive [DecidableEq M] (h : l.Room b) (hr : l.Readable)
    (U : Finset M) (m : M) :
    Path (l.Small b) (l.agrees (G := G)) 1 (l.buffers (l.central U) l.outgoing)
      (l.buffers (l.central (insert m U)) l.outgoing) := by
  obtain ⟨e, he, hm, hd⟩ := hr m
  have ht := h.buffers (Y := l.outgoing) (fun _ ↦ Subset.rfl)
  refine .refine l.home (l.src e) ⟨ht _ _, ht _ _⟩ (ht _ _) (fun j hj ↦ ?_)
    (fun x y hh ↦ ?_) (fun x y hh hi ↦ ?_)
  · simp [buffers, central, hj]
  · refine ⟨hh.1, fun a ha ↦ hh.2.1 a ?_, hh.2.2⟩
    simp only [buffers, central, ↓reduceIte] at ha ⊢
    exact mem_insert_of_mem ha
  refine ⟨hh.1, fun a ha ↦ ?_, hh.2.2⟩
  simp only [buffers, central, ↓reduceIte] at ha
  rcases mem_insert.1 ha with rfl | ha
  · exact recover_control hm (hi.1 _ (l.mem_bank.2 ⟨he.1, rfl⟩))
      (hh.1 _ (l.mem_bank.2 ⟨he.2, hd⟩)) (hi.2.2 _ (l.mem_outgoing.2 ⟨he, rfl⟩))
  exact hh.2.1 _ (by simpa [buffers, central] using ha)

/-- If the layout is readable and `l.Room b`, then `|M|` two-block steps remove the control values
from the home block; the gauges at the boundary vertices and the values of the boundary links stay.
-/
theorem release_controls (h : l.Room b) (hr : l.Readable) :
    Path (l.Small b) (l.agrees (G := G)) (Fintype.card M)
      (l.buffers (l.central univ) l.outgoing) (l.buffers (fun _ ↦ ∅) l.outgoing) := by
  classical
  have hh := Path.batch univ (fun U ↦ l.buffers (l.central U) l.outgoing)
    (fun m _ U _ _ ↦ revive G h hr U m)
  have he : l.central ∅ = fun _ ↦ ∅ := by funext; simp [central]
  simpa only [he, card_univ] using hh.symm

end LGT.GaugeSweep.Layout

end

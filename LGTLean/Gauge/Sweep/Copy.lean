/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Layout

/-!
# Copying the control values to all blocks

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

After the interior links have been computed, every block holds the gauges at its boundary vertices,
and the home block the control values. The main result `LGT.GaugeSweep.Layout.broadcast` copies all
control values to all blocks with `|I| - 1` two-block steps, one from the home block to each other
block; the same number of steps undoes the copy. The memory bound is `LGT.GaugeSweep.Layout.Room`:
for each block, the number of its boundary vertices, of the marks, and of the boundary links from
it to other blocks is together at most `b`. The values of the links inside a block are functions of
these and need no memory (`LGT.GaugeSweep.Layout.Room.fits`).

## Main definitions

* `LGT.GaugeSweep.Layout.exports` — the boundary links from a block to other blocks.
* `LGT.GaugeSweep.Layout.Room` — the memory bound for the boundary stage.
* `LGT.GaugeSweep.Layout.buffers` — blocks that store all their boundary gauges.

## Main results

* `LGT.GaugeSweep.Layout.broadcast` — copying the control values costs `|I| - 1` steps.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

/-- The boundary links from the block `i` to other blocks. -/
def exports (l : Layout V E I M) (i : I) :=
  (l.outgoing i).filter fun e ↦ l.dst e ≠ i

/-- `b` group elements suffice in each block for the gauges of its boundary vertices, all control
values and the values of the boundary links that leave the block. -/
def Room (l : Layout V E I M) (b : ℕ) : Prop :=
  ∀ i, (l.bank i).card + Fintype.card M + (l.exports i).card ≤ b

/-- If `l.Room b`, then a record of the block `i` consisting of gauges at its boundary vertices,
control values and values of boundary links that start in `i` is determined by `b` group elements.
-/
theorem Room.fits (h : l.Room b) {T : Finset V} (ht : T ⊆ l.bank i)
    (U : Finset M) {Y : Finset E} (hy : Y ⊆ l.outgoing i) :
    l.Small b (Bag.mk T U Y) := by
  refine ⟨⟨l.bank i, univ, l.exports i⟩, ?_, fun x y he ↦
    ⟨fun _ hv ↦ he.1 _ (ht hv), fun _ _ ↦ he.2.1 _ (mem_univ _), fun e ha ↦ ?_⟩⟩
  · simpa only [Bag.fits, card_univ] using h i
  have hh := hy ha
  by_cases hd : l.dst e = i
  · obtain ⟨⟨h1, h2⟩, h3⟩ := l.mem_outgoing.1 hh
    have hm : l.initial x e = l.initial y e := by
      unfold initial
      cases l.mark e with
      | none => rfl
      | some m => exact he.2.1 _ (mem_univ m)
    rw [result, result, he.1 _ (l.mem_bank.2 ⟨h1, h3⟩), he.1 _ (l.mem_bank.2 ⟨h2, hd⟩), hm]
  exact he.2.2 e (mem_filter.2 ⟨hh, hd⟩)

variable (l)

/-- The records in which each block `i` stores the gauges at its boundary vertices, the control
values `C i` and the link values `Y i`. -/
def buffers (C : I → Finset M) (Y : I → Finset E) (i : I) : Bag V E M :=
  ⟨l.bank i, C i, Y i⟩

/-- The control values `U` in the home block, and none in the others. -/
def central (U : Finset M) (i : I) := if i = l.home then U else ∅

/-- All control values in the home block and in the blocks of `S`, and none elsewhere. -/
def copies (S : Finset I) (i : I) :=
  if i ∈ S then univ else l.central univ i

variable {l} {Y : I → Finset E}

/-- Under `l.Room b`, the records `l.buffers C Y` are determined by `b` group elements per block if
the links in `Y i` start in `i`. -/
theorem Room.buffers (h : l.Room b) (hy : ∀ i, Y i ⊆ l.outgoing i) (C : I → Finset M)
    (i : I) : l.Small b (l.buffers C Y i) :=
  h.fits Subset.rfl _ (hy i)

variable (G)

private theorem copy_one (h : l.Room b) (hy : ∀ i, Y i ⊆ l.outgoing i) (S : Finset I)
    (i : I) :
    Path (l.Small b) (l.agrees (G := G)) 1 (l.buffers (l.copies S) Y)
      (l.buffers (l.copies (insert i S)) Y) := by
  have hh (S : Finset I) : l.copies S l.home = univ := by simp [copies, central]
  refine Path.refine i l.home ⟨h.buffers hy _ _, h.buffers hy _ _⟩
    (h.buffers hy _ _) (fun j hj ↦ ?_) (fun x y ht ↦ ?_) (fun x y hi ho ↦ ?_)
  · simp [buffers, copies, hj]
  · exact ⟨ht.1, fun a _ ↦ ht.2.1 a (by simp [buffers, copies]), ht.2.2⟩
  exact ⟨hi.1, fun a _ ↦ ho.2.1 a (by simp [buffers, hh]), hi.2.2⟩

/-- With `|I| - 1` two-block steps the control values, stored in the home block, are copied to all
blocks. The gauges at the boundary vertices and the link values `Y i`, for boundary links starting
in `i`, stay in place. -/
theorem broadcast [Fintype I] (h : l.Room b) (hy : ∀ i, Y i ⊆ l.outgoing i) :
    Path (l.Small b) (l.agrees (G := G)) (Fintype.card I - 1)
      (l.buffers (l.central univ) Y) (l.buffers (fun _ ↦ univ) Y) := by
  have hh := Path.batch (univ.erase l.home) (fun S ↦ l.buffers (l.copies S) Y)
    (fun i _ S _ _ ↦ copy_one G h hy S i)
  have he : l.copies (univ.erase l.home) = fun _ ↦ univ := by
    funext i
    by_cases ho : i = l.home <;> simp [copies, central, ho]
  have h0 : l.copies ∅ = l.central univ := by funext i; simp [copies]
  rwa [he, h0, card_erase_of_mem (mem_univ _), card_univ] at hh

end LGT.GaugeSweep.Layout

end

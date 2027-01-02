/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Record
import Mathlib.Data.Fintype.Powerset

/-!
# Boundary links, interior links and blocks

The setting is a layout `l : LGT.GaugeSweep.Layout V E I M`: a directed graph with vertices `V`,
links `E` and a root vertex, in which a link may carry a mark `m : M`; a division of the vertices
into blocks `i : I`; a finite set `l.core` of vertices, called boundary vertices here; and one
chosen link for every block, its pivot. For a group `G`, an input `x = (k, c)` consists of a gauge
transformation `k : V → G` with `k root = 1` and of a control value `c m : G` for every mark. The
value of the link `e` is

  `u e = k (src e) * c (mark e) * (k (dst e))⁻¹`   (`LGT.GaugeSweep.Layout.result`),

without the middle factor if `e` has no mark. A link with both ends at boundary vertices is a
boundary link, every other link an interior link. The home block is the block of the root.

This file names the sets of links and vertices that occur in the computation of all `u e` and
states the compatibility conditions `LGT.GaugeSweep.Layout.Valid`: the pivot of a block is a
boundary link that starts in it; an interior link has both ends in the same block; a marked
interior link lies in the home block, where the control values are stored, and either its source is
a boundary vertex or its mark occurs on a boundary link as well. The last condition guarantees that
a control value can be read back when the last interior link with its mark has been computed.

## Main definitions

* `LGT.GaugeSweep.Layout.bank` — the boundary vertices of a block.
* `LGT.GaugeSweep.Layout.outer`, `LGT.GaugeSweep.Layout.inner` — the boundary links and the
  interior links.
* `LGT.GaugeSweep.Layout.outgoing` — the boundary links that start in a block.
* `LGT.GaugeSweep.Layout.pairs` — the ordered pairs of blocks joined by a boundary link.
* `LGT.GaugeSweep.Layout.remote` — the boundary links that are not pivots.
* `LGT.GaugeSweep.Layout.Valid` — the compatibility conditions.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable (l : Layout V E I M) {e : E} {v : V} {i j : I}

/-- The home block, the block of the root. The control values are stored here at the start. -/
def home := l.owner l.root

/-- The block in which a link starts. -/
def src (e : E) := l.owner (l.graph.src e)

/-- The block in which a link ends. -/
def dst (e : E) := l.owner (l.graph.dst e)

/-- `e` is a boundary link: both ends are boundary vertices. -/
def OnCore (e : E) := l.graph.src e ∈ l.core ∧ l.graph.dst e ∈ l.core

/-- The conditions on a layout under which the computation works. -/
structure Valid : Prop where
  /-- The pivot of the block `i` starts in `i`. -/
  base : ∀ i, l.src (l.pivot i) = i
  /-- The pivots are boundary links. -/
  retained : ∀ i, l.OnCore (l.pivot i)
  /-- An interior link starts and ends in the same block. If it has the mark `m`, this is the home
  block, and its source is a boundary vertex or some boundary link has the mark `m` too. -/
  interior : ∀ e, ¬ l.OnCore e → l.src e = l.dst e ∧ ∀ m, l.mark e = some m →
    l.src e = l.home ∧ (l.graph.src e ∈ l.core ∨ ∃ a, l.OnCore a ∧ l.mark a = some m)

/-- `e` is the pivot of the block in which it starts. -/
def IsPivot (e : E) : Prop := l.pivot (l.src e) = e

variable {l}

theorem Valid.pivot (h : l.Valid) (i : I) : l.IsPivot (l.pivot i) := by
  rw [IsPivot, h.base]

/-- Different blocks have different pivots. -/
theorem Valid.pivot_inj (h : l.Valid) : Function.Injective l.pivot :=
  Function.LeftInverse.injective h.base

theorem Valid.onCore (h : l.Valid) (he : l.IsPivot e) : l.OnCore e :=
  he ▸ h.retained (l.src e)

variable (l) [DecidableEq I]

/-- The boundary vertices of the block `i`. -/
def bank (i : I) := l.core.filter fun v ↦ l.owner v = i

@[simp] theorem mem_bank : v ∈ l.bank i ↔ v ∈ l.core ∧ l.owner v = i := mem_filter

variable [Fintype E]

open scoped Classical in
/-- The boundary links, those with both ends at boundary vertices. -/
def outer := univ.filter l.OnCore

omit [DecidableEq I] in
@[simp] theorem mem_outer : e ∈ l.outer ↔ l.OnCore e := by simp [outer]

/-- The boundary links that start in the block `i`, whether they end in `i` or in another block. -/
def outgoing (i : I) := l.outer.filter fun e ↦ l.src e = i

@[simp] theorem mem_outgoing : e ∈ l.outgoing i ↔ l.OnCore e ∧ l.src e = i := by
  simp [outgoing]

/-- The ordered pairs of blocks `(i, j)` with a boundary link from `i` to `j`, including `i = j`. -/
def pairs := l.outer.image fun e ↦ (l.src e, l.dst e)

theorem mem_pairs (he : l.OnCore e) : (l.src e, l.dst e) ∈ l.pairs :=
  mem_image_of_mem _ ((l.mem_outer).2 he)

omit [DecidableEq I]
variable [DecidableEq E]

/-- The interior links, those with at least one end that is not a boundary vertex. -/
def inner := l.outerᶜ

@[simp] theorem mem_inner : e ∈ l.inner ↔ ¬l.OnCore e := by simp [inner]

/-- The boundary links that are not pivots. Their values are computed in the buffer of a block and
then moved to their own sites. -/
def remote [Fintype I] := l.outer \ univ.image l.pivot

variable {l}

/-- A link is in `l.remote` if and only if it is a boundary link and not a pivot. -/
theorem Valid.mem_remote [Fintype I] (h : l.Valid) :
    e ∈ l.remote ↔ l.OnCore e ∧ ¬ l.IsPivot e := by
  rw [remote, mem_sdiff, mem_outer]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · intro hh
    obtain ⟨i, -, rfl⟩ := mem_image.1 hh
    exact h.pivot i
  intro hp
  exact mem_image.2 ⟨_, mem_univ _, hp⟩

end LGT.GaugeSweep.Layout

end

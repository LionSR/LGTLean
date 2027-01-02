/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Exchange

/-!
# One two-site gate for every interior link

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

The home block also stores the control values that are still needed. This file puts the steps
together as changes of records on the whole register, which has one site for each link. After the
links `S`, the site of a pivot holds the buffer of its block, the site of a link in `S` holds its
value `u e`, and the site of any other link holds its initial record
(`LGT.GaugeSweep.Layout.Timing.running`). Computing the next link `e` changes only the site of `e`
and the pivot of its block, hence costs one two-site gate.

The bound on the memory is the hypothesis `t.Width b`: at all times each buffer holds at most `b`
gauges and control values, the gauge at the root not counted.

## Main definitions

* `LGT.GaugeSweep.Layout.Timing.Width` — the bound on the buffers.
* `LGT.GaugeSweep.Layout.Timing.running` — the records of all sites after the links `S`.

## Main results

* `LGT.GaugeSweep.Layout.Timing.fits` — all records are determined by `b ≥ 1` group elements.
* `LGT.GaugeSweep.Layout.Timing.Next.gate` — the next link costs one two-site gate.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

variable [Fintype M]

/-- At every stage of the sweep, the buffer of each block holds at most `b` group elements: the
gauges at its boundary vertices and at its interior vertices in use, except the root, and the
control values still needed if it is the home block. -/
def Width (t : l.Timing) (b : ℕ) : Prop :=
  ∀ S, Earlier l.inner t.score S → ∀ i,
    ((t.kept S i).erase l.root).card + (l.central (l.live S) i).card ≤ b

/-- The records of all sites after the links `S`: the buffer of the block at its pivot, the value
`u e` at the site of a link `e ∈ S`, and the initial record at the site of every other link. -/
def running (t : l.Timing) (S : Finset E) (e : E) :=
  if l.pivot (l.src e) = e then t.buffer S (l.src e)
  else if e ∈ S then output e else t.seed e

omit [Fintype E] in
/-- The pivot of the block `i` holds the buffer of `i`. -/
theorem pivot (t : l.Timing) (hl : l.Valid) (S : Finset E) (i : I) :
    t.running S (l.pivot i) = t.buffer S i := by simp [running, hl.base]

/-- If `t.Width b` and `b ≥ 1`, then at each stage of the sweep every record is determined by `b`
group elements. -/
theorem fits (hw : t.Width b) (hb : 0 < b) (hp : Earlier l.inner t.score S) (e : E) :
    l.Small b (t.running S e) := by
  unfold running
  split
  · apply l.small_erase
    simpa only [buffer, card_empty, add_zero] using hw S hp (l.src e)
  apply l.small
  unfold Bag.fits
  split
  · simpa [output] using (show 1 ≤ b from hb)
  simpa [seed] using (t.raw_size e).trans hb

private theorem fixed (h : t.Next S e) (hl : l.Valid) (k : E) (hk : k ≠ l.pivot (l.src e))
    (hk' : k ≠ e) : t.running S k = t.running (insert e S) k := by
  simp only [running, mem_insert, hk', false_or]
  split
  · rename_i hp
    have hi : l.src k ≠ l.src e := fun he ↦ hk (hp.symm.trans (congrArg l.pivot he))
    simp only [buffer, h.stable hl hi, h.unchanged hl hi]
  rfl

variable (G) in
/-- For an admissible next link `e` after `S`, one two-site gate, on the site of `e` and the pivot
of its block, leads from the records after `S` to those after `S ∪ {e}`. -/
theorem Next.gate (h : t.Next S e) (hl : l.Valid) (hw : t.Width b) (hb : 0 < b) :
    l.Route G b 1 (t.running S) (t.running (insert e S)) := by
  have hn : l.pivot (l.src e) ≠ e := fun he ↦ (l.mem_inner.1 h.inner) (hl.onCore he)
  refine .change (l.pivot (l.src e)) e ⟨fits hw hb h.past _, fits hw hb h.past _⟩
    ⟨fits hw hb h.done _, fits hw hb h.done _⟩ (fixed h hl) (fun x y ↦ ?_)
  have he1 : t.running S e = t.seed e := by simp [running, hn, h.fresh]
  have he2 : t.running (insert e S) e = output e := by simp [running, hn]
  rw [pivot t hl, pivot t hl, he1, he2]
  exact h.exchange G hl x y

end LGT.GaugeSweep.Layout.Timing

end

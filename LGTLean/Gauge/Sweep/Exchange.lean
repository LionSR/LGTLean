/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Live
import LGTLean.Gauge.Sweep.Release

/-!
# One step of the sweep preserves information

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

The home block also stores the control values that are still needed (`LGT.GaugeSweep.Layout.live`).
Let `e` be the next interior link after `S`. Before the step the buffer of its block has the record
`t.buffer S`, and the site of `e` has the record `t.seed e`, the gauge at the vertex whose first
link is `e`, if there is one. After the step the buffer has the record `t.buffer (S ∪ {e})` and the
site of `e` stores the value `u e`. The main result `LGT.GaugeSweep.Layout.Timing.Next.exchange`
says that the two pairs of records distinguish the same inputs, so that a reversible gate on the
two sites leads from one to the other. Forwards, both gauges at `e` and its control value are
available. Backwards, if `e` is the last link at its source `v`, then `k v` follows from `u e`, the
control value and the gauge at the end of `e`, which is still in the buffer.

## Main definitions

* `LGT.GaugeSweep.Layout.Timing.buffer` — the record of a block after the links `S`.
* `LGT.GaugeSweep.Layout.Timing.seed` — the record of the site of an interior link at the start.

## Main results

* `LGT.GaugeSweep.Layout.Timing.Next.exchange` — the step at `e` preserves the joint information.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

/-- A step at the link `e` does not change the gauges stored in the other blocks. -/
theorem Next.stable (h : t.Next S e) (hl : l.Valid) (hi : i ≠ l.src e) :
    t.kept S i = t.kept (insert e S) i := by
  ext v
  by_cases hv : l.owner v = i
  · by_cases hc : v ∈ l.core
    · simp [hc]
    have hd : t.down v ≠ e := fun he ↦ hi
      (hv.symm.trans (h.resident hl (.inr (he ▸ t.enters v hc))))
    have hu : t.up v ≠ e := fun he ↦ hi
      (hv.symm.trans (h.resident hl (.inl (he ▸ t.leaves v hc))))
    simp [hd, hu]
  simp [hv]

omit [Fintype E] in
private theorem sources (h : v ∈ t.kept (insert e S) i) :
    v ∈ t.kept S i ∨ v ∈ t.raw e := by
  simp only [mem_kept, mem_raw, mem_frontier, mem_insert] at h ⊢
  grind

variable [Fintype M]

/-- The record of the buffer of the block `i` after the links `S`: the gauges `t.kept S i` and, in
the home block, the control values that are still needed. -/
def buffer (t : l.Timing) (S : Finset E) (i : I) : Bag V E M :=
  ⟨t.kept S i, l.central (l.live S) i, ∅⟩

/-- The record of the site of `e` at the start: the gauges of the vertices whose first link is `e`,
at most one. -/
def seed (t : l.Timing) (e : E) : Bag V E M := ⟨t.raw e, ∅, ∅⟩

variable (G) in
/-- **Conservation of information.** Let `e` be an admissible next link after `S`. Two inputs agree
on the buffer of its block after `S` and on the initial record of the site of `e` if and only if
they agree on the buffer after `S ∪ {e}` and on the value `u e`. -/
theorem Next.exchange (h : t.Next S e) (hl : l.Valid) (x y : l.Input G) :
    (l.agrees (t.buffer S (l.src e)) x y ∧ l.agrees (t.seed e) x y) ↔
    (l.agrees (t.buffer (insert e S) (l.src e)) x y ∧ l.agrees (output e) x y) := by
  simp only [agrees, buffer, seed, output, notMem_empty, IsEmpty.forall_iff,
    implies_true, and_true, true_and, mem_singleton, forall_eq]
  constructor
  · rintro ⟨⟨hk, hc⟩, hr⟩
    have hh (v) (hv : v ∈ t.kept S (l.src e) ∨ v ∈ t.raw e) :
        x.1.val v = y.1.val v := hv.elim (hk v) (hr v)
    refine ⟨⟨fun v hv ↦ hh v (sources hv), fun m hm ↦
      hc m (l.kept_controls hm)⟩, ?_⟩
    simp only [result, h.available hl hc,
      hh _ (h.before hl (.inl rfl)), hh _ (h.before hl (.inr rfl))]
  rintro ⟨⟨hk, hc⟩, he⟩
  have hctrl := h.recover hl hk hc he
  have hh (v) (hv : v ∈ t.kept S (l.src e) ∨ v ∈ t.raw e) : x.1.val v = y.1.val v := by
    by_cases ha : v ∈ l.core
    · exact hk v (t.mem_kept.2 ⟨.inl ha, hv.elim (fun h ↦ (t.mem_kept.1 h).2)
        fun h ↦ False.elim ((t.mem_raw.1 h).1 ha)⟩)
    by_cases hu : t.up v = e
    · have h1 : x.1.val (l.graph.src e) = y.1.val (l.graph.src e) := by
        simpa only [result, h.available hl hctrl, hk _ (h.destination hl), mul_left_inj] using he
      rwa [← hu, t.leaves v ha] at h1
    exact hk v (h.save hl hv hu)
  exact ⟨⟨fun v h ↦ hh v (.inl h), hctrl⟩, fun v h ↦ hh v (.inr h)⟩

end LGT.GaugeSweep.Layout.Timing

end

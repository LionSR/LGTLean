/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Compile

/-!
# A single block: one gate for every link but one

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

This file treats layouts with only one block. After the interior sweep, the single buffer stores
the gauges at the boundary vertices and the control values still needed. These data and the values
of all boundary links determine each other, provided that the root is a boundary vertex, the
boundary vertices are connected by unmarked boundary links, and each mark occurs on some link.
Hence the boundary stage is a change of the record at one site and costs nothing. With one gate for
each interior link and one for each boundary link other than the pivot, the total is `|E| - 1`.

## Main results

* `LGT.GaugeSweep.Layout.Timing.route_one` — all link values for `|E| - 1` two-site gates.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

variable [Fintype M] [Subsingleton I]

omit [Fintype V] [DecidableEq V] [DecidableEq I] [Subsingleton I] in
private theorem on_boundary (hm : ∀ m, ∃ e, l.mark e = some m)
    {m : M} (h : m ∈ l.live l.inner) :
    ∃ e, l.OnCore e ∧ l.mark e = some m := by
  obtain ⟨e, he⟩ := hm m
  by_cases hi : e ∈ l.inner
  · obtain ⟨f, hf, ha⟩ := mem_live.1 h e hi he
    exact ⟨f, not_not.1 (mt (l.mem_inner (e := f)).2 hf), ha⟩
  exact ⟨e, not_not.1 (mt (l.mem_inner (e := e)).2 hi), he⟩

omit [Fintype V] [DecidableEq V] in
private theorem closure (hr : l.root ∈ l.core) (hc : l.Connected)
    (hm : ∀ m, ∃ e, l.mark e = some m) (x y : l.Input G) :
    l.agrees (frontierEnd l l.home) x y ↔ l.agrees (l.readyLinks l.home) x y := by
  simp only [frontierEnd, buffers, central, ↓reduceIte, readyLinks, agrees, notMem_empty,
    IsEmpty.forall_iff, implies_true, and_true, true_and]
  have bank (v : V) (hv : v ∈ l.core) : v ∈ l.bank l.home :=
    l.mem_bank.2 ⟨hv, Subsingleton.elim ..⟩
  constructor
  · rintro ⟨hv, hm⟩ e he
    have hh := (l.mem_outgoing.1 he).1
    have hs : l.initial x e = l.initial y e := by
      unfold initial
      cases ha : l.mark e with
      | none => rfl
      | some m => exact hm m (live_before ha (fun h ↦ l.mem_inner.1 h hh))
    rw [result, result, hs, hv _ (bank _ hh.1), hv _ (bank _ hh.2)]
  intro h
  have hv := hc l.home (fun v ↦ x.1.val v = y.1.val v)
    ⟨_, bank _ hr, x.1.property.trans y.1.property.symm⟩
    (fun e he _ ha ↦ result_iff ha (h _ he))
  refine ⟨hv, fun m ho ↦ ?_⟩
  obtain ⟨e, he, ha⟩ := on_boundary hm ho
  exact recover_control ha (hv _ (bank _ he.1)) (hv _ (bank _ he.2))
    (h _ (l.mem_outgoing.2 ⟨he, Subsingleton.elim ..⟩))

variable (G)

/-- **One block.** Let all vertices belong to one block. If the layout is valid, the root is a
boundary vertex, the boundary is connected by unmarked links, each mark occurs on some link,
`t.Width b` with `b ≥ 1`, and the values of all boundary links are determined by `b` group
elements, then a program of cost `|E| - 1` computes the value of each link at its site. -/
theorem route_one (hl : l.Valid) (hw : t.Width b) (hb : 0 < b)
    (hr : l.root ∈ l.core) (hc : l.Connected) (hm : ∀ m, ∃ e, l.mark e = some m)
    (ho : ∀ i, l.Small b (l.readyLinks i)) :
    l.Route G b (Fintype.card E - 1) (t.running ∅) output := by
  let _ := Fintype.ofFinite I
  have hp := sweep G hl hw hb
  have ht : l.Route G b 0 (l.place (frontierEnd l)) (l.place l.readyLinks) := by
    refine .local (l.pivot l.home) ?_ ?_ ?_ ?_
    · rw [← t.running_end]
      exact fits hw hb ⟨Subset.rfl, fun _ _ _ h _ ↦ h⟩ _
    · rw [hl.place]
      exact ho l.home
    · intro k hk
      have hh : l.pivot (l.src k) ≠ k := by rwa [Subsingleton.elim (l.src k) l.home, ne_comm]
      simp [place, hh]
    rw [hl.place, hl.place]
    exact closure hr hc hm
  refine ((hp.trans ht).trans (deliver G hl ho hb)).mono ?_
  have hh := hl.outputs
  have hn : Fintype.card I = 1 := Fintype.card_eq_one_iff.2 ⟨l.home, fun _ ↦ Subsingleton.elim ..⟩
  omega

end LGT.GaugeSweep.Layout.Timing

end

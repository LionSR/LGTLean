/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Timing

/-!
# The gauges at the ends of the next link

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

`LGT.GaugeSweep.Layout.Timing.Next t S e` says that `e` is a possible next link after the set `S`.
This file shows that the gauges needed for `u e` are available and which of them survive the step.
Before the step, the gauge at each end of `e` is in the buffer of the block of `e` or at the site
of `e`. After the step, the gauge at the end of `e` is in the buffer, and the only gauge that can
be lost is that of a vertex `v` with `t.up v = e`.

## Main definitions

* `LGT.GaugeSweep.Layout.Timing.Next` — `e` is an admissible next link after `S`.

## Main results

* `LGT.GaugeSweep.Layout.Timing.Next.before` — both gauges are available before the step.
* `LGT.GaugeSweep.Layout.Timing.Next.save` — the gauges that remain after the step.
* `LGT.GaugeSweep.Layout.Timing.Next.destination` — the gauge at the end of `e` remains.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

/-- The interior link `e` can be computed next, after exactly the links in `S` have been computed.
-/
structure Next (t : l.Timing) (S : Finset E) (e : E) : Prop where
  /-- `e` is an interior link. -/
  inner : e ∈ l.inner
  /-- `e` has not been computed. -/
  fresh : e ∉ S
  /-- With a link, `S` contains all strictly earlier interior links. -/
  past : Earlier l.inner t.score S
  /-- All interior links strictly earlier than `e` are in `S`. -/
  ready : ∀ j ∈ l.inner, t.score j < t.score e → j ∈ S

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
/-- After the step, `S ∪ {e}` again contains with a link all strictly earlier interior links. -/
theorem Next.done (h : t.Next S e) : Earlier l.inner t.score (insert e S) :=
  h.past.insert h.inner h.ready

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
/-- The next link starts and ends in the same block. -/
theorem Next.ends (h : t.Next S e) (hl : l.Valid) : l.src e = l.dst e :=
  (hl.interior _ (l.mem_inner.1 h.inner)).1

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
/-- Both ends of the next link `e` belong to the block in which `e` starts. -/
theorem Next.resident (h : t.Next S e) (hl : l.Valid) (hi : l.Incident e v) :
    l.owner v = l.src e := by
  rcases hi with rfl | rfl
  exacts [rfl, (h.ends hl).symm]

/-- Before the step, the gauge at an end `v` of `e` is in the buffer of the block of `e`, or it is
stored at the site of `e` because `e` is the first link at `v`. -/
theorem Next.before (h : t.Next S e) (hl : l.Valid) (hi : l.Incident e v) :
    v ∈ t.kept S (l.src e) ∨ v ∈ t.raw e := by
  by_cases hv : v ∈ l.core
  · exact .inl (t.mem_kept.2 ⟨.inl hv, h.resident hl hi⟩)
  by_cases hd : t.down v = e
  · exact .inr (t.mem_raw.2 ⟨hv, hd⟩)
  left
  refine t.mem_kept.2 ⟨.inr (t.mem_frontier.2 ⟨hv, ?_, ?_⟩), h.resident hl hi⟩
  · exact h.ready _ (l.mem_inner.2 (t.first_inner hv)) (t.first v hv e hi hd)
  intro hu
  have hn : t.up v ≠ e := fun he ↦ h.fresh (he ▸ hu)
  exact h.fresh (h.past.2 _ hu e h.inner (t.last v hv e hi hn))

/-- If the gauge at `v` is in the buffer of the block of `e` or at the site of `e`, and `e` is not
the last link at `v`, then it is in the buffer after the step. -/
theorem Next.save (h : t.Next S e) (hl : l.Valid)
    (hv : v ∈ t.kept S (l.src e) ∨ v ∈ t.raw e) (hne : t.up v ≠ e) :
    v ∈ t.kept (insert e S) (l.src e) := by
  simp only [mem_kept, mem_raw, mem_frontier, mem_insert] at hv ⊢
  rcases hv with ⟨hh, hi⟩ | ⟨hc, hd⟩
  · exact ⟨hh.imp_right (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, .inr h2, not_or.2 ⟨hne, h3⟩⟩), hi⟩
  refine ⟨.inr ⟨hc, .inl hd, not_or.2 ⟨hne, ?_⟩⟩, h.resident hl (.inr ?_)⟩
  · intro hu
    have hii : l.Incident e v := .inr (hd ▸ t.enters v hc)
    exact h.fresh (h.past.2 _ hu e h.inner (t.last v hc e hii hne))
  rw [← hd, t.enters v hc]

/-- After the step, the gauge at the end of `e` is in the buffer of the block of `e`. -/
theorem Next.destination (h : t.Next S e) (hl : l.Valid) :
    l.graph.dst e ∈ t.kept (insert e S) (l.src e) := by
  by_cases hv : l.graph.dst e ∈ l.core
  · exact t.mem_kept.2 ⟨.inl hv, (h.ends hl).symm⟩
  refine h.save hl (h.before hl (.inr rfl)) fun he ↦ t.escape _ hv ?_
  rw [he]

end LGT.GaugeSweep.Layout.Timing

end

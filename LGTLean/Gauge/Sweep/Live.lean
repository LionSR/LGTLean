/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Copy
import LGTLean.Gauge.Sweep.Endpoint

/-!
# The control values still needed during the sweep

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

The buffer of the home block also holds control values. A mark `m` is live after the links `S` if
no link in `S` has the mark `m`, or some link outside `S` has it (`LGT.GaugeSweep.Layout.live`).
Only live control values are stored. This file shows that dropping them is reversible. If `m`
ceases to be live when the interior link `e` is computed, then `e` is the last link with the mark
`m`; by the conditions `LGT.GaugeSweep.Layout.Valid` its source is a boundary vertex, hence the
gauges at both ends of `e` are still in the buffer, and together with `u e` they determine `c m`.

## Main definitions

* `LGT.GaugeSweep.Layout.live` — the marks whose control value is still stored.

## Main results

* `LGT.GaugeSweep.Layout.Timing.Next.available` — the control value needed for the next link is in
  the buffer of its block.
* `LGT.GaugeSweep.Layout.Timing.Next.recover` — the data after a step determine the control values
  stored before it.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable {l : Layout V E I M} {e : E} {S T : Finset E} {m : M} {i : I}
  [Fintype M]

open scoped Classical in
/-- The marks that are still stored after the links `S` have been computed: those that no link in
`S` carries, and those that some link outside `S` carries. -/
def live (l : Layout V E I M) (S : Finset E) : Finset M :=
  univ.filter fun m ↦ ∀ e ∈ S, l.mark e = some m → ∃ a ∉ S, l.mark a = some m

theorem mem_live : m ∈ l.live S ↔
    ∀ e ∈ S, l.mark e = some m → ∃ a ∉ S, l.mark a = some m := by
  simp [live]

@[simp] theorem live_empty (l : Layout V E I M) : l.live ∅ = univ := by
  ext
  simp [mem_live]

/-- The mark of a link that is not in `S` is live. -/
theorem live_before (h : l.mark e = some m) (he : e ∉ S) : m ∈ l.live S :=
  mem_live.2 fun _ _ _ ↦ ⟨_, he, h⟩

/-- Fewer marks are live after more links. -/
theorem live_mono (l : Layout V E I M) (h : S ⊆ T) : l.live T ⊆ l.live S := by
  intro m hm
  apply mem_live.2
  intro a ha hh
  obtain ⟨f, hf, h'⟩ := mem_live.1 hm a (h ha) hh
  exact ⟨_, fun he ↦ hf (h he), h'⟩

variable [DecidableEq E] [DecidableEq I] [Fintype E]

omit [DecidableEq I] [Fintype E] in
/-- If `m` is live after `S` and no longer after `S ∪ {e}`, then `m` is the mark of `e`. -/
theorem last_mark (hm : m ∈ l.live S) (h : m ∉ l.live (insert e S)) :
    l.mark e = some m := by
  by_contra he
  apply h
  refine mem_live.2 fun a ha hh ↦ ?_
  obtain ⟨f, hf, h'⟩ := mem_live.1 hm a
    ((mem_insert.1 ha).resolve_left fun h ↦ he (h ▸ hh)) hh
  exact ⟨_, fun h ↦ (mem_insert.1 h).elim (fun h ↦ he (h ▸ h')) hf, h'⟩

namespace Timing.Next

variable {t : l.Timing}

omit [DecidableEq I] in
/-- If the mark `m` ceases to be live with the next link `e`, then `e` starts at a boundary vertex.
-/
theorem last_source (h : t.Next S e) (hl : l.Valid)
    (hm : m ∈ l.live S) (hd : m ∉ l.live (insert e S)) :
    l.graph.src e ∈ l.core := by
  have ha := (hl.interior e (l.mem_inner.1 h.inner)).2 m (last_mark hm hd)
  refine ha.2.resolve_right ?_
  rintro ⟨a, ha, he⟩
  exact hd (live_before he (fun hh ↦ l.mem_inner.1 (h.done.1 hh) ha))

/-- A step at the link `e` does not change the control values stored in the other blocks. -/
theorem unchanged (h : t.Next S e) (hl : l.Valid) (hi : i ≠ l.src e) :
    l.central (l.live S) i = l.central (l.live (insert e S)) i := by
  by_cases he : i = l.home
  · rw [central, central, ite_eq_left he, ite_eq_left he]
    refine Subset.antisymm ?_ (l.live_mono (subset_insert ..))
    intro m hm
    by_contra hd
    exact hi (he.trans ((hl.interior e (l.mem_inner.1 h.inner)).2 m (last_mark hm hd)).1.symm)
  simp [central, he]

/-- If the inputs `x` and `y` agree on the control values stored in the block of the next link `e`,
then `e` has the same value before the gauge transformation for both. -/
theorem available (h : t.Next S e) (hl : l.Valid) {x y : l.Input G}
    (hc : ∀ m ∈ l.central (l.live S) (l.src e), x.2 m = y.2 m) :
    l.initial x e = l.initial y e := by
  unfold initial
  cases hm : l.mark e with
  | none => rfl
  | some m =>
    apply hc
    rw [central, ite_eq_left ((hl.interior e (l.mem_inner.1 h.inner)).2 m hm).1]
    exact live_before hm h.fresh

end Timing.Next


omit [Fintype E] in
/-- The control values stored in a block after the links `S ∪ {e}` are among those stored after
`S`. -/
theorem kept_controls (l : Layout V E I M) :
    l.central (l.live (insert e S)) i ⊆ l.central (l.live S) i := by
  unfold central
  split
  exacts [l.live_mono (subset_insert ..), Subset.rfl]

variable [Fintype V] [DecidableEq V] {t : l.Timing}

/-- After the step at `e`, the gauges and control values in the buffer of the block of `e`,
together with the value `u e`, determine all control values stored there before the step. -/
theorem Timing.Next.recover (h : t.Next S e) (hl : l.Valid) {x y : l.Input G}
    (hk : ∀ v ∈ t.kept (insert e S) (l.src e), x.1.val v = y.1.val v)
    (hc : ∀ m ∈ l.central (l.live (insert e S)) (l.src e), x.2 m = y.2 m)
    (he : l.result x e = l.result y e) :
    ∀ m ∈ l.central (l.live S) (l.src e), x.2 m = y.2 m := by
  intro m hm
  unfold central at hm hc
  split at hm
  · rename_i ha
    rw [ite_eq_left ha] at hc
    by_cases hd : m ∈ l.live (insert e S)
    · exact hc m hd
    have hs := h.last_source hl hm hd
    exact recover_control (last_mark hm hd)
      (hk _ (t.mem_kept.2 ⟨.inl hs, rfl⟩)) (hk _ (h.destination hl)) he
  exact (notMem_empty _ hm).elim

end LGT.GaugeSweep.Layout

end

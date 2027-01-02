/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Prepare
import LGTLean.Gauge.Sweep.Symbols

/-!
# The initial register contents form a product set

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

For a finite group let `t.start b x` be the contents of the registers, `b` group elements at each
link, before the first gate, for the input `x`. Each gauge `k v` is stored at exactly one site: at
the pivot of its block for a boundary vertex, and at the link `t.down v` for an interior vertex
(`LGT.GaugeSweep.Layout.Timing.address`). All control values are stored at the pivot of the home
block. Therefore, if at each site the contents for some input are chosen, one input realizes all
choices (`LGT.GaugeSweep.Layout.Timing.combine`). So the superposition of all inputs with
amplitudes that depend on the control values only is a product state over the sites.

## Main definitions

* `LGT.GaugeSweep.Layout.Timing.address` — the site at which a gauge is stored at the start.
* `LGT.GaugeSweep.Layout.Timing.start` — the initial contents of the registers.

## Main results

* `LGT.GaugeSweep.Layout.Timing.combine` — the possible initial contents are a product set.
* `LGT.GaugeSweep.Layout.Timing.controls` — the home pivot determines all control values.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

/-- The site at which the gauge at `v` is stored at the start: the pivot of the block of `v` if `v`
is a boundary vertex, and the first link at `v` otherwise. -/
def address (t : l.Timing) (v : V) :=
  if v ∈ l.core then l.pivot (l.owner v) else t.down v

variable [Fintype M]

omit [Fintype E] in
private theorem where_vertex (t : l.Timing)
    (hv : v ∈ (t.running ∅ e).vertices) : t.address v = e := by
  by_cases he : l.pivot (l.src e) = e
  · have hh : v ∈ l.bank (l.src e) := by
      simpa only [running, he, ↓reduceIte, buffer, live_empty, kept_empty] using hv
    obtain ⟨h1, h2⟩ := l.mem_bank.1 hh
    rw [address, ite_eq_left h1, h2, he]
  obtain ⟨h1, h2⟩ := t.mem_raw.1
    (show v ∈ t.raw e by simpa only [running, he, ↓reduceIte, notMem_empty, seed] using hv)
  rw [address, ite_eq_right h1, h2]

omit [Fintype E] in
private theorem where_control (t : l.Timing) {m : M}
    (hm : m ∈ (t.running ∅ e).controls) : l.pivot l.home = e := by
  by_cases he : l.pivot (l.src e) = e
  · have hh : m ∈ l.central univ (l.src e) := by
      simpa only [running, he, ↓reduceIte, buffer, live_empty] using hm
    by_cases hs : l.src e = l.home
    · rw [← hs, he]
    simp [central, hs] at hh
  simp [running, he, seed] at hm

variable [Finite G]

/-- The contents of the register at the site `e` before the first gate, for the input `x`. -/
def start (t : l.Timing) (b : ℕ) (x : l.Input G) (e : E) :=
  l.compact b (t.running ∅ e) x

/-- If `t.Width b` and `b ≥ 1`, then the initial contents at the site `e` are the same for two
inputs if and only if they agree on the initial record of `e`. -/
theorem start_eq (hw : t.Width b) (hb : 0 < b) (e : E) (x y : l.Input G) :
    t.start b x e = t.start b y e ↔ l.agrees (t.running ∅ e) x y :=
  l.compact_eq _ (fits hw hb ⟨empty_subset _, by simp⟩ e) _ _

/-- **The initial contents form a product set.** For any choice of an input `f e` at each site `e`
there is one input whose initial contents at each `e` are those of `f e`. -/
theorem combine (hw : t.Width b) (hb : 0 < b) (f : E → l.Input G) :
    ∃ x : l.Input G, ∀ e, t.start b x e = t.start b (f e) e := by
  let k := fun v ↦ (f (t.address v)).1.val v
  let x : l.Input G := (⟨k, (f (t.address l.root)).1.property⟩, (f (l.pivot l.home)).2)
  refine ⟨x, fun e ↦ (start_eq hw hb _ _ _).2 ⟨fun v hv ↦ ?_, fun m hm ↦ ?_, fun a ha ↦ ?_⟩⟩
  · change (f (t.address v)).1.val v = _
    rw [t.where_vertex hv]
  · change (f (l.pivot l.home)).2 m = _
    rw [t.where_control hm]
  by_cases hi : l.pivot (l.src e) = e <;> simp [running, buffer, seed, hi] at ha

/-- In a valid layout, two inputs with the same initial contents at the pivot of the home block
have the same control values. -/
theorem controls (hl : l.Valid) (hw : t.Width b) (hb : 0 < b) {x y : l.Input G}
    (h : t.start b x (l.pivot l.home) = t.start b y (l.pivot l.home)) :
    x.2 = y.2 := by
  have hh := (start_eq hw hb _ _ _).1 h
  funext m
  exact hh.2.1 m (by simp [pivot t hl, buffer, central])

end LGT.GaugeSweep.Layout.Timing

end

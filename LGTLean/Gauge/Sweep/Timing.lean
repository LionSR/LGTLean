/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Layout

/-!
# First and last links of the interior vertices

The setting is a layout `l : LGT.GaugeSweep.Layout V E I M`: a directed graph with vertices `V`,
links `E` and a root vertex, in which a link may carry a mark `m : M`; a division of the vertices
into blocks `i : I`; a finite set `l.core` of vertices, called boundary vertices here; and one
chosen link for every block, its pivot. For a group `G`, an input `x = (k, c)` consists of a gauge
transformation `k : V → G` with `k root = 1` and of a control value `c m : G` for every mark. The
value of the link `e` is

  `u e = k (src e) * c (mark e) * (k (dst e))⁻¹`   (`LGT.GaugeSweep.Layout.result`),

without the middle factor if `e` has no mark. A link with both ends at boundary vertices is a
boundary link, every other link an interior link. The home block is the block of the root.

The values of the interior links are computed one at a time. A timing
`LGT.GaugeSweep.Layout.Timing` gives the order. Each interior vertex `v` (a vertex not in `l.core`)
has among the links at `v` a strictly first one, `down v`, which enters `v`, and a strictly last
one, `up v`, which leaves `v` to another vertex. Links with equal score may be computed in any
order. At the start, `k v` is stored at the site of the link `down v`, which has to take part in
the first step anyway; after the link `up v`, `k v` is no longer needed.

If `S` is the set of links computed so far, the moving part of the memory is the set of interior
vertices `v` with `down v ∈ S` and `up v ∉ S`.

## Main definitions

* `LGT.GaugeSweep.Layout.Timing` — an order with first and last links.
* `LGT.GaugeSweep.Layout.Timing.frontier` — the interior vertices in memory after the links `S`.
* `LGT.GaugeSweep.Layout.Timing.kept` — the vertices in the buffer of a block after the links `S`.
* `LGT.GaugeSweep.Layout.Timing.raw` — the vertices whose gauge starts at the site of a link.

## Main results

* `LGT.GaugeSweep.Layout.Timing.raw_size` — at most one gauge starts at the site of a link.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

/-- The vertex `v` is the source or the end of the link `e`. -/
def Incident (l : Layout V E I M) (e : E) (v : V) :=
  l.graph.src e = v ∨ l.graph.dst e = v

/-- An order of the links in which every interior vertex has a strictly first link, entering it,
and a strictly last link, leaving it. The functions are defined on all vertices; the conditions
concern only the interior ones. -/
structure Timing (l : Layout V E I M) where
  /-- The first link at an interior vertex. -/
  down : V → E
  /-- The last link at an interior vertex. -/
  up : V → E
  /-- The time of a link. Links with the same time may be computed in any order. -/
  score : E → ℕ
  /-- The first link at `v` ends at `v`. -/
  enters : ∀ v ∉ l.core, l.graph.dst (down v) = v
  /-- The last link at `v` starts at `v`. -/
  leaves : ∀ v ∉ l.core, l.graph.src (up v) = v
  /-- The last link at `v` is not a loop. -/
  escape : ∀ v ∉ l.core, l.graph.dst (up v) ≠ v
  /-- The first and the last link at `v` are different. -/
  different : ∀ v ∉ l.core, down v ≠ up v
  /-- Every other link at `v` is strictly later than `down v`. -/
  first : ∀ v ∉ l.core, ∀ e, l.Incident e v → down v ≠ e → score (down v) < score e
  /-- Every other link at `v` is strictly earlier than `up v`. -/
  last : ∀ v ∉ l.core, ∀ e, l.Incident e v → up v ≠ e → score e < score (up v)

variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}

namespace Timing

variable (t : l.Timing)

/-- The first link at an interior vertex is an interior link. -/
theorem first_inner (hv : v ∉ l.core) : ¬l.OnCore (t.down v) :=
  fun h ↦ hv (t.enters v hv ▸ h.2)

/-- The last link at an interior vertex is an interior link. -/
theorem last_inner (hv : v ∉ l.core) : ¬l.OnCore (t.up v) :=
  fun h ↦ hv (t.leaves v hv ▸ h.1)

variable [Fintype V] [DecidableEq V] [DecidableEq E] {S : Finset E}

/-- The interior vertices whose first link is in `S` and whose last link is not. Their gauges are
in memory after the links `S` have been computed. -/
def frontier (S : Finset E) := univ.filter fun v ↦
  v ∉ l.core ∧ t.down v ∈ S ∧ t.up v ∉ S

/-- The interior vertices `v` whose first link is `e`. Their gauges are stored at the site of `e`
at the start; there is at most one. -/
def raw (e : E) := univ.filter fun v ↦ v ∉ l.core ∧ t.down v = e

@[simp] theorem mem_raw : v ∈ t.raw e ↔ v ∉ l.core ∧ t.down v = e := by simp [raw]

@[simp] theorem mem_frontier : v ∈ t.frontier S ↔
    v ∉ l.core ∧ t.down v ∈ S ∧ t.up v ∉ S := by simp [frontier]

/-- At most one vertex has `e` as its first link, namely the end of `e`. -/
theorem raw_size (e : E) : (t.raw e).card ≤ 1 := by
  refine card_le_one.2 fun u hu v hv ↦ ?_
  obtain ⟨hu', rfl⟩ := t.mem_raw.1 hu
  obtain ⟨hv, he⟩ := t.mem_raw.1 hv
  rw [← t.enters u hu', ← he, t.enters v hv]

/-- No interior vertex has a boundary link as its first link. -/
theorem raw_empty (he : l.OnCore e) : t.raw e = ∅ := by
  refine eq_empty_of_forall_notMem (fun v hv ↦ ?_)
  obtain ⟨hv', rfl⟩ := t.mem_raw.1 hv
  exact t.first_inner hv' he

variable [DecidableEq I]

/-- The vertices of the block `i` whose gauges are in its buffer after the links `S`: its boundary
vertices and its vertices in `t.frontier S`. -/
def kept (S : Finset E) (i : I) :=
  (l.core ∪ t.frontier S).filter fun v ↦ l.owner v = i

@[simp] theorem mem_kept :
    v ∈ t.kept S i ↔ (v ∈ l.core ∨ v ∈ t.frontier S) ∧ l.owner v = i := by
  simp [kept]

/-- Before the first link the buffer of a block holds the gauges of its boundary vertices. -/
theorem kept_empty (i : I) : t.kept ∅ i = l.bank i := by
  ext
  simp

end Timing

end LGT.GaugeSweep.Layout

end

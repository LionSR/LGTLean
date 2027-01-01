/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Layout

/-!
# An edge order for a single sweep

For each vertex outside the retained boundary, prescribe distinct
first and last incident edges. The first points into the vertex
and carries its raw value in the input. The last points out and
allows that value to be forgotten reversibly.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

def Incident (l : Layout V E I M) (e : E) (v : V) :=
  l.graph.src e = v ∨ l.graph.dst e = v

/-- Only strict precedence is needed. -/
structure Timing (l : Layout V E I M) where
  down : V → E
  up : V → E
  score : E → ℕ
  enters : ∀ v ∉ l.core, l.graph.dst (down v) = v
  leaves : ∀ v ∉ l.core, l.graph.src (up v) = v
  escape : ∀ v ∉ l.core, l.graph.dst (up v) ≠ v
  different : ∀ v ∉ l.core, down v ≠ up v
  first : ∀ v ∉ l.core, ∀ e, l.Incident e v → down v ≠ e → score (down v) < score e
  last : ∀ v ∉ l.core, ∀ e, l.Incident e v → up v ≠ e → score e < score (up v)

variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}

namespace Timing

variable (t : l.Timing)

theorem first_inner (hv : v ∉ l.core) : ¬l.OnCore (t.down v) :=
  fun h ↦ hv (t.enters v hv ▸ h.2)

theorem last_inner (hv : v ∉ l.core) : ¬l.OnCore (t.up v) :=
  fun h ↦ hv (t.leaves v hv ▸ h.1)

variable [Fintype V] [DecidableEq V] [DecidableEq E] {S : Finset E}

/-- A vertex is loaded when its first link is emitted and retained
until its last link is emitted. -/
def frontier (S : Finset E) := univ.filter fun v ↦
  v ∉ l.core ∧ t.down v ∈ S ∧ t.up v ∉ S

/-- Each raw vertex value starts at a distinct site. -/
def raw (e : E) := univ.filter fun v ↦ v ∉ l.core ∧ t.down v = e

@[simp] theorem mem_raw : v ∈ t.raw e ↔ v ∉ l.core ∧ t.down v = e := by simp [raw]

@[simp] theorem mem_frontier : v ∈ t.frontier S ↔
    v ∉ l.core ∧ t.down v ∈ S ∧ t.up v ∉ S := by simp [frontier]

theorem raw_size (e : E) : (t.raw e).card ≤ 1 := by
  refine card_le_one.2 fun u hu v hv ↦ ?_
  obtain ⟨hu', rfl⟩ := t.mem_raw.1 hu
  obtain ⟨hv, he⟩ := t.mem_raw.1 hv
  rw [← t.enters u hu', ← he, t.enters v hv]

theorem raw_empty (he : l.OnCore e) : t.raw e = ∅ := by
  refine eq_empty_of_forall_notMem (fun v hv ↦ ?_)
  obtain ⟨hv', rfl⟩ := t.mem_raw.1 hv
  exact t.first_inner hv' he

variable [DecidableEq I]

/-- All the gauges, including the persistent boundary gauges, known
to a block at this point. -/
def kept (S : Finset E) (i : I) :=
  (l.core ∪ t.frontier S).filter fun v ↦ l.owner v = i

@[simp] theorem mem_kept :
    v ∈ t.kept S i ↔ (v ∈ l.core ∨ v ∈ t.frontier S) ∧ l.owner v = i := by
  simp [kept]

theorem kept_empty (i : I) : t.kept ∅ i = l.bank i := by
  ext
  simp

end Timing

end LGT.GaugeSweep.Layout

end

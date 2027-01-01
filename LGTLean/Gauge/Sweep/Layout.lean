/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Record
import Mathlib.Data.Fintype.Powerset

/-!
# Boundary blocks and their pivot registers

A core link has both endpoints on the retained vertex set. Its
source block will store the result until the final distribution.
Every other link is local to one block and has no control marker.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable (l : Layout V E I M) {e : E} {v : V} {i j : I}

def home := l.owner l.root

def src (e : E) := l.owner (l.graph.src e)

def dst (e : E) := l.owner (l.graph.dst e)

def OnCore (e : E) := l.graph.src e ∈ l.core ∧ l.graph.dst e ∈ l.core

/-- Each block has one buffer at a core link. Inter-block links
lie on the core. Marked interior links may read home controls.
If their source is transient the mark must stay live on the core. -/
structure Valid : Prop where
  base : ∀ i, l.src (l.pivot i) = i
  retained : ∀ i, l.OnCore (l.pivot i)
  interior : ∀ e, ¬ l.OnCore e → l.src e = l.dst e ∧ ∀ m, l.mark e = some m →
    l.src e = l.home ∧ (l.graph.src e ∈ l.core ∨ ∃ a, l.OnCore a ∧ l.mark a = some m)

def IsPivot (e : E) : Prop := l.pivot (l.src e) = e

variable {l}

theorem Valid.pivot (h : l.Valid) (i : I) : l.IsPivot (l.pivot i) := by
  rw [IsPivot, h.base]

theorem Valid.pivot_inj (h : l.Valid) : Function.Injective l.pivot :=
  Function.LeftInverse.injective h.base

theorem Valid.onCore (h : l.Valid) (he : l.IsPivot e) : l.OnCore e :=
  he ▸ h.retained (l.src e)

variable (l) [DecidableEq I]

/-- Boundary vertices of a single block. -/
def bank (i : I) := l.core.filter fun v ↦ l.owner v = i

@[simp] theorem mem_bank : v ∈ l.bank i ↔ v ∈ l.core ∧ l.owner v = i := mem_filter

variable [Fintype E]

open scoped Classical in
/-- Links produced at the boundary stage. -/
def outer := univ.filter l.OnCore

omit [DecidableEq I] in
@[simp] theorem mem_outer : e ∈ l.outer ↔ l.OnCore e := by simp [outer]

/-- Links produced in one block, including its outgoing bridges. -/
def outgoing (i : I) := l.outer.filter fun e ↦ l.src e = i

@[simp] theorem mem_outgoing : e ∈ l.outgoing i ↔ l.OnCore e ∧ l.src e = i := by
  simp [outgoing]

/-- All ordered block pairs needed by the boundary stage. -/
def pairs := l.outer.image fun e ↦ (l.src e, l.dst e)

theorem mem_pairs (he : l.OnCore e) : (l.src e, l.dst e) ∈ l.pairs :=
  mem_image_of_mem _ ((l.mem_outer).2 he)

omit [DecidableEq I]
variable [DecidableEq E]

/-- All remaining links, to be emitted by a sweep. -/
def inner := l.outerᶜ

@[simp] theorem mem_inner : e ∈ l.inner ↔ ¬l.OnCore e := by simp [inner]

/-- The link values that have to move from a pivot to another site. -/
def remote [Fintype I] := l.outer \ univ.image l.pivot

variable {l}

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

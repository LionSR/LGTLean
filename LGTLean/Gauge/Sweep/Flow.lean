/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Contact

/-!
# Sequences of steps that move control values between blocks

The setting is a layout `l : LGT.GaugeSweep.Layout V E I M`: a directed graph with vertices `V`,
links `E` and a root vertex, in which a link may carry a mark `m : M`; a division of the vertices
into blocks `i : I`; a finite set `l.core` of vertices, called boundary vertices here; and one
chosen link for every block, its pivot. For a group `G`, an input `x = (k, c)` consists of a gauge
transformation `k : V → G` with `k root = 1` and of a control value `c m : G` for every mark. The
value of the link `e` is

  `u e = k (src e) * c (mark e) * (k (dst e))⁻¹`   (`LGT.GaugeSweep.Layout.result`),

without the middle factor if `e` has no mark. A link with both ends at boundary vertices is a
boundary link, every other link an interior link. The home block is the block of the root.

A record (`LGT.GaugeSweep.Bag`) is a list of vertices, marks and links; a site with this record
knows the values `k v`, `c m` and `u e` of its entries. A reversible program
(`ManyBody.Routing.Path`) changes the records of one site at no cost, or of two sites at cost one,
such that the sites involved together determine the same data before and after; the costs in the
statements are upper bounds. At all times the record of each site is determined by at most `b` group
elements (`LGT.GaugeSweep.Layout.Small`). In this file the sites are the blocks.

In one step on two blocks `z = (i, j)` the values of all boundary links from `i` to `j` are
computed, and the places of the control values may change from `C` to `D`, where `C m i` says that
the value of `m` is stored in the block `i`; the admissible changes are
`LGT.GaugeSweep.Layout.Contact`. This file composes such steps. `l.Flow n S C D` says that `n`
steps compute the links of all pairs in `S` and change the places of the control values from `C` to
`D`, for all groups, whatever pairs have been computed before. The cost counts pairs of blocks, and
not links or control values.

## Main definitions

* `LGT.GaugeSweep.Layout.Flow` — a sequence of steps with its cost, its pairs and its effect.
* `LGT.GaugeSweep.Layout.atHome` — all control values are in the home block only.
* `LGT.GaugeSweep.Layout.emptyPacket` — no control value is stored anywhere.

## Main results

* `LGT.GaugeSweep.Layout.Flow.trans`, `LGT.GaugeSweep.Layout.Flow.strip` — composition of steps.
* `LGT.GaugeSweep.Layout.Flow.bare` — pairs without marked links.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable {C D : M → I → Prop} {z : I × I} {S T : Finset (I × I)} {m : M}

variable {C' : M → I → Prop} {n k : ℕ}

/-- For every group and every memory bound `b` with `l.Room b`, and after the steps for any set of
pairs `T`, a program of cost `n` computes the boundary links of the pairs in `S` and changes the
places of the control values from `C` to `D`. -/
def Flow (l : Layout V E I M) (n : ℕ) (S : Finset (I × I)) (C D : M → I → Prop) : Prop :=
  ∀ (G : Type) [Group G] {b : ℕ}, l.Room b → ∀ T : Finset (I × I),
    Path (l.Small b) (l.agrees (G := G)) n (l.frame T C) (l.frame (T ∪ S) D)

/-- No steps, no pairs and no change. -/
theorem Flow.refl : l.Flow 0 ∅ C C := by
  intro G _ b _ S
  rw [union_empty]
  exact .refl

/-- Two sequences of steps in succession: the costs add up and the sets of pairs are united. -/
theorem Flow.trans (h : l.Flow n S C D) (h' : l.Flow k T D C') :
    l.Flow (n + k) (S ∪ T) C C' := by
  intro G _ b hb A
  rw [← union_assoc]
  exact (h G hb A).trans (h' G hb _)

/-- The cost may be replaced by a larger one. -/
theorem Flow.mono (h : l.Flow n S C D) (hn : n ≤ k) : l.Flow k S C D :=
  by intro G _ b hb T; exact (h G hb T).mono hn

/-- One admissible step has cost one and computes the links of one pair. -/
theorem Contact.flow (h : l.Contact z C D) : l.Flow 1 {z} C D := by
  intro G _ b hb S
  rw [union_singleton]
  exact h.step G hb S

/-- If the step at the pair `f j` can change the places of the control values from `A j` to
`A (j + 1)`, for all `j < n`, then `n` steps change them from `A 0` to `A n` and compute the links
of the pairs `f 0, …, f (n - 1)`. -/
theorem Flow.strip (f : ℕ → I × I) (A : ℕ → M → I → Prop)
    (h : ∀ j < n, l.Contact (f j) (A j) (A (j + 1))) :
    l.Flow n ((range n).image f) (A 0) (A n) := by
  induction n with
  | zero => simp only [range_zero, image_empty]; exact Flow.refl
  | succ n ih =>
    have hh := (ih fun j hj ↦ h j (by omega)).trans (h n (by omega)).flow
    rwa [range_add_one, image_insert, ← union_singleton]

/-- If no boundary link of the pairs in `S` is marked, their links are computed in `|S|` steps with
the control values staying in place. -/
theorem Flow.bare (h : ∀ z ∈ S, ∀ m, ¬l.Uses z m) :
    l.Flow S.card S C C := by
  induction S using Finset.induction with
  | empty => rw [card_empty]; exact Flow.refl
  | @insert a S ha ih =>
    have hh := ih fun z hz ↦ h z (mem_insert_of_mem hz)
    have hc : l.Contact a C C := ⟨fun _ _ _ _ ↦ Iff.rfl,
      fun m ↦ by simp [h _ (mem_insert_self a S) m]⟩
    rw [card_insert_of_notMem ha, ← union_singleton]
    exact hh.trans hc.flow

/-- All control values are stored in the home block, and only there. -/
def atHome (l : Layout V E I M) (_ : M) (i : I) := i = l.home

/-- No control value is stored in any block. -/
def emptyPacket (_ : M) (_ : I) : Prop := False

end LGT.GaugeSweep.Layout

end

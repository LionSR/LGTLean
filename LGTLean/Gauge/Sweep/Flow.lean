/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Contact

/-!
# Composing schedules on the blocks

Count each contact once, regardless of the number of links it produces
or the number of control transfers it implements.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

variable {C D : M → I → Prop} {z : I × I} {S T : Finset (I × I)} {m : M}

variable {C' : M → I → Prop} {n k : ℕ}

/-- Transport controls from `C` to `D` and produce the set `S` of
bundles with any previously completed bundles left intact. -/
def Flow (l : Layout V E I M) (n : ℕ) (S : Finset (I × I)) (C D : M → I → Prop) : Prop :=
  ∀ (G : Type) [Group G] {b : ℕ}, l.Room b → ∀ T : Finset (I × I),
    Path (l.Small b) (l.agrees (G := G)) n (l.frame T C) (l.frame (T ∪ S) D)

theorem Flow.refl : l.Flow 0 ∅ C C := by
  intro G _ b _ S
  rw [union_empty]
  exact .refl

theorem Flow.trans (h : l.Flow n S C D) (h' : l.Flow k T D C') :
    l.Flow (n + k) (S ∪ T) C C' := by
  intro G _ b hb A
  rw [← union_assoc]
  exact (h G hb A).trans (h' G hb _)

theorem Flow.mono (h : l.Flow n S C D) (hn : n ≤ k) : l.Flow k S C D :=
  by intro G _ b hb T; exact (h G hb T).mono hn

theorem Contact.flow (h : l.Contact z C D) : l.Flow 1 {z} C D := by
  intro G _ b hb S
  rw [union_singleton]
  exact h.step G hb S

/-- Emit an ordered strip, one bundle per contact. -/
theorem Flow.strip (f : ℕ → I × I) (A : ℕ → M → I → Prop)
    (h : ∀ j < n, l.Contact (f j) (A j) (A (j + 1))) :
    l.Flow n ((range n).image f) (A 0) (A n) := by
  induction n with
  | zero => simp only [range_zero, image_empty]; exact Flow.refl
  | succ n ih =>
    have hh := (ih fun j hj ↦ h j (by omega)).trans (h n (by omega)).flow
    rwa [range_add_one, image_insert, ← union_singleton]

/-- Keep control locations fixed when no marks are involved. -/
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

/-- The two endpoints of the controlled phase. -/
def atHome (l : Layout V E I M) (_ : M) (i : I) := i = l.home

def emptyPacket (_ : M) (_ : I) : Prop := False

end LGT.GaugeSweep.Layout

end

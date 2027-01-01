/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Layout

/-!
# Distributing the coherent controls

Only the home block receives the winding symbols in the input.
Sharing them in the computational basis and reversing the operation
costs two interactions per other block.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

/-- Internal links are functions of the block gauges and controls.
Only links leaving the block need further storage. -/
def exports (l : Layout V E I M) (i : I) :=
  (l.outgoing i).filter fun e ↦ l.dst e ≠ i

/-- Sufficient memory for any intermediate boundary record. -/
def Room (l : Layout V E I M) (b : ℕ) : Prop :=
  ∀ i, (l.bank i).card + Fintype.card M + (l.exports i).card ≤ b

theorem Room.fits (h : l.Room b) {T : Finset V} (ht : T ⊆ l.bank i)
    (U : Finset M) {Y : Finset E} (hy : Y ⊆ l.outgoing i) :
    l.Small b (Bag.mk T U Y) := by
  refine ⟨⟨l.bank i, univ, l.exports i⟩, ?_, fun x y he ↦
    ⟨fun _ hv ↦ he.1 _ (ht hv), fun _ _ ↦ he.2.1 _ (mem_univ _), fun e ha ↦ ?_⟩⟩
  · simpa only [Bag.fits, card_univ] using h i
  have hh := hy ha
  by_cases hd : l.dst e = i
  · obtain ⟨⟨h1, h2⟩, h3⟩ := l.mem_outgoing.1 hh
    have hm : l.initial x e = l.initial y e := by
      unfold initial
      cases l.mark e with
      | none => rfl
      | some m => exact he.2.1 _ (mem_univ m)
    rw [result, result, he.1 _ (l.mem_bank.2 ⟨h1, h3⟩), he.1 _ (l.mem_bank.2 ⟨h2, hd⟩), hm]
  exact he.2.2 e (mem_filter.2 ⟨hh, hd⟩)

variable (l)

/-- The state of the block buffers between the interior sweep and erasure. -/
def buffers (C : I → Finset M) (Y : I → Finset E) (i : I) : Bag V E M :=
  ⟨l.bank i, C i, Y i⟩

/-- Only the home site holds the specified controls. -/
def central (U : Finset M) (i : I) := if i = l.home then U else ∅

/-- Also make each control available to all blocks in `S`. -/
def copies (S : Finset I) (i : I) :=
  if i ∈ S then univ else l.central univ i

variable {l} {Y : I → Finset E}

theorem Room.buffers (h : l.Room b) (hy : ∀ i, Y i ⊆ l.outgoing i) (C : I → Finset M)
    (i : I) : l.Small b (l.buffers C Y i) :=
  h.fits Subset.rfl _ (hy i)

variable (G)

private theorem copy_one (h : l.Room b) (hy : ∀ i, Y i ⊆ l.outgoing i) (S : Finset I)
    (i : I) :
    Path (l.Small b) (l.agrees (G := G)) 1 (l.buffers (l.copies S) Y)
      (l.buffers (l.copies (insert i S)) Y) := by
  have hh (S : Finset I) : l.copies S l.home = univ := by simp [copies, central]
  refine Path.refine i l.home ⟨h.buffers hy _ _, h.buffers hy _ _⟩
    (h.buffers hy _ _) (fun j hj ↦ ?_) (fun x y ht ↦ ?_) (fun x y hi ho ↦ ?_)
  · simp [buffers, copies, hj]
  · exact ⟨ht.1, fun a _ ↦ ht.2.1 a (by simp [buffers, copies]), ht.2.2⟩
  exact ⟨hi.1, fun a _ ↦ ho.2.1 a (by simp [buffers, hh]), hi.2.2⟩

theorem broadcast [Fintype I] (h : l.Room b) (hy : ∀ i, Y i ⊆ l.outgoing i) :
    Path (l.Small b) (l.agrees (G := G)) (Fintype.card I - 1)
      (l.buffers (l.central univ) Y) (l.buffers (fun _ ↦ univ) Y) := by
  have hh := Path.batch (univ.erase l.home) (fun S ↦ l.buffers (l.copies S) Y)
    (fun i _ S _ _ ↦ copy_one G h hy S i)
  have he : l.copies (univ.erase l.home) = fun _ ↦ univ := by
    funext i
    by_cases ho : i = l.home <;> simp [copies, central, ho]
  have h0 : l.copies ∅ = l.central univ := by funext i; simp [copies]
  rwa [he, h0, card_erase_of_mem (mem_univ _), card_univ] at hh

end LGT.GaugeSweep.Layout

end

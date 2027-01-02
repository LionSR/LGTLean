/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Skeleton

/-!
# Remove all live copies of the controls

First reverse the broadcast. Once each control occurs on a link
arriving at the home block, both endpoints and the computed link
suffice to erase its last copy in one interaction.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable [DecidableEq I] [Fintype E] [Fintype M]
  {l : Layout V E I M} {b : ℕ} {i j : I} {e : E}

/-- Each marker can be read back at home with a single partner. -/
def Readable (l : Layout V E I M) : Prop :=
  ∀ m, ∃ e, l.OnCore e ∧ l.mark e = some m ∧ l.dst e = l.home

variable (G)

private theorem revive [DecidableEq M] (h : l.Room b) (hr : l.Readable)
    (U : Finset M) (m : M) :
    Path (l.Small b) (l.agrees (G := G)) 1 (l.buffers (l.central U) l.outgoing)
      (l.buffers (l.central (insert m U)) l.outgoing) := by
  obtain ⟨e, he, hm, hd⟩ := hr m
  have ht := h.buffers (Y := l.outgoing) (fun _ ↦ Subset.rfl)
  refine .refine l.home (l.src e) ⟨ht _ _, ht _ _⟩ (ht _ _) (fun j hj ↦ ?_)
    (fun x y hh ↦ ?_) (fun x y hh hi ↦ ?_)
  · simp [buffers, central, hj]
  · refine ⟨hh.1, fun a ha ↦ hh.2.1 a ?_, hh.2.2⟩
    simp only [buffers, central, ↓reduceIte] at ha ⊢
    exact mem_insert_of_mem ha
  refine ⟨hh.1, fun a ha ↦ ?_, hh.2.2⟩
  simp only [buffers, central, ↓reduceIte] at ha
  rcases mem_insert.1 ha with rfl | ha
  · exact recover_control hm (hi.1 _ (l.mem_bank.2 ⟨he.1, rfl⟩))
      (hh.1 _ (l.mem_bank.2 ⟨he.2, hd⟩)) (hi.2.2 _ (l.mem_outgoing.2 ⟨he, rfl⟩))
  exact hh.2.1 _ (by simpa [buffers, central] using ha)

theorem release_controls (h : l.Room b) (hr : l.Readable) :
    Path (l.Small b) (l.agrees (G := G)) (Fintype.card M)
      (l.buffers (l.central univ) l.outgoing) (l.buffers (fun _ ↦ ∅) l.outgoing) := by
  classical
  have hh := Path.batch univ (fun U ↦ l.buffers (l.central U) l.outgoing)
    (fun m _ U _ _ ↦ revive G h hr U m)
  have he : l.central ∅ = fun _ ↦ ∅ := by funext; simp [central]
  simpa only [he, card_univ] using hh.symm

end LGT.GaugeSweep.Layout

end

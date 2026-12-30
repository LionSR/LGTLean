/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareDual
import LGTLean.Gauge.SpanningForest

/-!
# Simultaneous forests on the square torus and its dual
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- No cycle on the selected links in either the primal or the dual lattice. -/
def TwoForests (D : Finset ℰ) : Prop :=
  (squareTorus L).ForestOn D ∧ (squareDual L).ForestOn D

theorem TwoForests.mono {S : Finset ℰ} (hD : TwoForests D) (hs : S ⊆ D) :
    TwoForests S := ⟨hD.1.mono hs, hD.2.mono hs⟩

theorem TwoForests.card (hD : TwoForests D) : D.card ≤ L ^ 2 - 1 := by
  by_cases hn : D.Nonempty
  · have h := (hD.1.card_lt hn).trans_le (card_le_univ _)
    rw [Fintype.card_prod, ZMod.card, ← sq] at h
    omega
  simp [not_nonempty_iff_eq_empty.1 hn]

/-- A single set of links spanning a tree on each of the two lattices. -/
def TreeCut (D : Finset ℰ) : Prop := TwoForests D ∧ D.card + 1 = L ^ 2

omit [NeZero L] in
theorem TreeCut.size (h : TreeCut D) : D.card = L ^ 2 - 1 := by
  rw [← h.2, Nat.add_sub_cancel]

theorem TreeCut.card_vertices (h : TreeCut D) : D.card + 1 = Fintype.card 𝒱 := by
  rw [h.2, Fintype.card_prod, ZMod.card, sq]

theorem TreeCut.compl_size (h : TreeCut D) : Dᶜ.card = D.card + 2 := by
  rw [card_compl, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool,
    ← sq, ← h.2]
  omega

end LGT.SquareTorus

end

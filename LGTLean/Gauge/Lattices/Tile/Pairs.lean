/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.BoundaryStage

/-!
# One interaction per directed neighboring pair

There are at most two such pairs out of each block, independent of
the length of the common interface. Counting all point-to-point
transfers gives a leading term of one interaction per physical link.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

private def neighbors (a : 𝓘 × Bool) :=
  (a.1, if a.2 then (a.1.1, next a.1.2) else (next a.1.1, a.1.2))

theorem bridges (hr : 0 < r) : (ℓ).bridges.card ≤ ((L - 1) / r + 1) ^ 2 * 2 := by
  have hh : (ℓ).bridges ⊆ univ.image (neighbors (L := L) (r := r)) := by
    intro z hz
    obtain ⟨hp, hd⟩ := mem_filter.1 hz
    obtain ⟨⟨⟨x, y⟩, d⟩, -, rfl⟩ := mem_image.1 hp
    refine mem_image.2 ⟨((index r x, index r y), d), mem_univ _, ?_⟩
    cases d
    · have h : index r (x + 1) ≠ index r x := fun h ↦ hd (Prod.ext h.symm rfl)
      exact Prod.ext rfl (Prod.ext (across hr h).symm rfl)
    have h : index r (y + 1) ≠ index r y := fun h ↦ hd (Prod.ext rfl h.symm)
    exact Prod.ext rfl (Prod.ext rfl (across hr h).symm)
  refine (card_le_card hh).trans (card_image_le.trans_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, ← sq]

theorem cost (hr : 0 < r) : (ℓ).cost + 1 ≤
    2 * L ^ 2 + 4 * ((L - 1) / r + 1) ^ 2 := by
  have hh := (valid (L := L) hr).cost
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card, ← sq] at hh
  have := bridges (L := L) hr
  omega

end LGT.SquareTorus.Tile

end

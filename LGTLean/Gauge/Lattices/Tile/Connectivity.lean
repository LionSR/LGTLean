/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.Root

/-!
# Every block boundary is internally connected

Use unmarked links alone. Follow a horizontal or vertical side to
its first coordinate, then the corresponding adjacent side to the
lower left corner.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

theorem connected (hr : 0 < r) : (ℓ).Connected := by
  intro i P hp h
  have row (x y : ZMod L) (hx : index r x = i.1) (hy : index r y = i.2)
      (hs : Side r y) : P (x, y) ↔ P (low i.1, y) := by
    refine along hr (fun z ↦ P (z, y)) (fun z hz hz' hn ↦ ?_) hx
    apply h ((z, y), false)
    · exact (ℓ).mem_outgoing.2 ⟨⟨core.2 (.inr hs), core.2 (.inr hs)⟩, Prod.ext hz hy⟩
    · exact Prod.ext hz' hy
    simp [tiles, marker, hn]
  have col (x y : ZMod L) (hx : index r x = i.1) (hy : index r y = i.2)
      (hs : Side r x) : P (x, y) ↔ P (x, low i.2) := by
    refine along hr (fun z ↦ P (x, z)) (fun z hz hz' hn ↦ ?_) hy
    apply h ((x, z), true)
    · exact (ℓ).mem_outgoing.2 ⟨⟨core.2 (.inl hs), core.2 (.inl hs)⟩, Prod.ext hx hz⟩
    · exact Prod.ext hx hz'
    simp [tiles, marker, hn]
  have corner (v : 𝒱) (hv : v ∈ (ℓ).bank i) : P v ↔ P (low i.1, low i.2) := by
    obtain ⟨hs, hx, hy⟩ := bank.1 hv
    rcases hs with hs | hs
    · exact (col _ _ hx hy hs).trans (row _ _ hx (low_index hr _) (side_low hr _))
    exact (row _ _ hx hy hs).trans (col _ _ (low_index hr _) hy (side_low hr _))
  obtain ⟨v, hv, ht⟩ := hp
  exact fun u hu ↦ (corner u hu).2 ((corner v hv).1 ht)

end LGT.SquareTorus.Tile

end

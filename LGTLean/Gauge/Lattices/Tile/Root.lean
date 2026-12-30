/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.Root
import LGTLean.Gauge.Sweep.ControlRelease

/-!
# Traversing the blocks and reading back the seam symbols

A monotone crossing towards the root never uses a periodic seam.
Only the two special links entering the origin are needed to
remove the last copies of the two controls.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

def level (i : 𝓘) := i.1.val + i.2.val

theorem rooted (hr : 0 < r) : (ℓ).Rooted level := by
  refine ⟨core.2 (.inl side_zero), ?_⟩
  rintro ⟨i, j⟩ h
  by_cases hi : i = index r (0 : ZMod L)
  · have hj : j ≠ index r (0 : ZMod L) := fun hj ↦ h (Prod.ext hi hj)
    obtain ⟨hn, -, ht⟩ := bridge hr hj
    refine ⟨((low i, low j - 1), true), ⟨core.2 (.inl (side_low hr i)),
      core.2 (.inl (side_low hr i))⟩, ?_, ?_, ?_⟩
    · simp [tiles, marker, hn]
    · change (index r (low i), index r (low j - 1 + 1)) = (i, j)
      rw [sub_add_cancel, low_index hr, low_index hr]
    change (index r (low i)).val + _ < i.val + j.val
    rw [low_index hr]
    exact Nat.add_lt_add_left ht _
  obtain ⟨hn, -, ht⟩ := bridge hr hi
  refine ⟨((low i - 1, low j), false), ⟨core.2 (.inr (side_low hr j)),
    core.2 (.inr (side_low hr j))⟩, ?_, ?_, ?_⟩
  · simp [tiles, marker, hn]
  · change (index r (low i - 1 + 1), index r (low j)) = (i, j)
    rw [sub_add_cancel, low_index hr, low_index hr]
  change _ + (index r (low j)).val < i.val + j.val
  rw [low_index hr]
  exact Nat.add_lt_add_right ht _

theorem readable : (ℓ).Readable := by
  rintro (_ | _)
  · exact ⟨((-1, 0), false), ⟨core.2 (.inr side_zero), core.2 (.inr side_zero)⟩,
      by simp [tiles, marker], by simp [tiles, Layout.dst, Layout.home, squareTorus]⟩
  exact ⟨((0, -1), true), ⟨core.2 (.inl side_zero), core.2 (.inl side_zero)⟩,
    by simp [tiles, marker], by simp [tiles, Layout.dst, Layout.home, squareTorus]⟩

end LGT.SquareTorus.Tile

end

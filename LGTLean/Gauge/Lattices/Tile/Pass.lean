/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Rim
import LGTLean.Gauge.Lattices.Tile.Timing

/-!
# One turn from the last row back to the last row

The maximum and minimum incident times at each transient vertex
are unique. No choice of order is required within a row.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Rim

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "ℓ" => loop L


def tick (e : ℰ) := 2 * (e.1.2 + 1).val + if e.2 then 1 else 0

variable {v : ZMod L × ZMod L} {e : (ZMod L × ZMod L) × Bool}

private theorem incident (h : (ℓ).Incident e v) :
    inLink v = e ∨ torusUp v = e ∨ tick e = 2 * (v.2 + 1).val := by
  rcases e with ⟨⟨x, y⟩, d⟩
  rcases h with rfl | rfl <;> cases d <;>
    simp [inLink, torusUp, loop, squareTorus, tick]

theorem step (h : v ∉ (ℓ).core) : (v.2 + 1).val = v.2.val + 1 :=
  LGT.val_add_one_of_ne_zero fun he ↦ h (core.2 (eq_neg_of_add_eq_zero_left he))

theorem incoming (h : v ∉ (ℓ).core) :
    tick (inLink v) + 1 = 2 * (v.2 + 1).val := by
  simp only [inLink, tick, sub_add_cancel, step h, ↓reduceIte]
  omega

/-- A single vertical pass, crossing the vertical seam first. -/
def pass (L : ℕ) [NeZero L] : (loop L).Timing where
  down := inLink
  up := torusUp
  score := tick
  enters v _ := by simp [inLink, loop, squareTorus]
  leaves _ _ := rfl
  escape v hv := by
    intro h
    have hn := step hv
    have he : v.2 + 1 = v.2 := congrArg Prod.snd h
    rw [he] at hn
    omega
  different v hv := by
    have hh := incoming hv
    intro he
    rw [he] at hh
    change 2 * (v.2 + 1).val + 1 + 1 = 2 * (v.2 + 1).val at hh
    omega
  first v hv e he hn := by
    have hh := incoming hv
    rcases (incident he).resolve_left hn with rfl | h
    · change tick (inLink v) < 2 * (v.2 + 1).val + 1
      omega
    omega
  last v hv e he hn := by
    have hh := incoming hv
    change tick e < 2 * (v.2 + 1).val + 1
    rcases incident he with rfl | h | h
    · omega
    · exact False.elim (hn h)
    omega

end LGT.SquareTorus.Tile.Rim

end

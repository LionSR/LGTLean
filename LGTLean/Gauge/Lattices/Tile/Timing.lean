/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Gauge.Sweep.Endpoint
import LGTLean.Gauge.Lattices.SquareTorusLinks

/-!
# Sweep one row of each block at a time

The incoming vertical link introduces a fresh interior vertex
before either horizontal use. The outgoing vertical link is the
last use. Every wraparound is in the boundary computation.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

def inLink (v : 𝒱) : ℰ := ((v.1, v.2 - 1), true)

def priority (e : ℰ) := 2 * e.1.2.val + if e.2 then 1 else 0

variable {v : ZMod L × ZMod L} {e : (ZMod L × ZMod L) × Bool}

private theorem incident (h : (ℓ).Incident e v) :
    inLink v = e ∨ torusUp v = e ∨ priority e = 2 * v.2.val := by
  rcases e with ⟨⟨x, y⟩, d⟩
  rcases h with rfl | rfl <;> cases d <;>
    simp [inLink, torusUp, tiles, squareTorus, priority]

theorem interior_row (h : v ∉ (ℓ).core) : ¬Side r v.2 :=
  fun hv ↦ h (core.2 (.inr hv))

theorem incoming_time (h : v ∉ (ℓ).core) :
    priority (inLink v) + 1 = 2 * v.2.val := by
  have hh := prev_val (interior_pos (interior_row h))
  simp only [inLink, priority, ↓reduceIte]
  omega

/-- Priority independent of the group, the gauge assignment and the
logical control values. -/
def timing (L : ℕ) [NeZero L] (hr : 0 < r) : (tiles L r).Timing where
  down := inLink
  up := torusUp
  score := priority
  enters v _ := by simp [inLink, tiles, squareTorus]
  leaves _ _ := rfl
  escape v hv := by
    intro h
    have hn := LGT.val_add_one_of_ne_zero (interior_next hr (interior_row hv))
    have he : v.2 + 1 = v.2 := congrArg Prod.snd h
    rw [he] at hn
    omega
  different v hv := by
    have hh := incoming_time hv
    intro he
    rw [he] at hh
    change 2 * v.2.val + 1 + 1 = 2 * v.2.val at hh
    omega
  first v hv e he hn := by
    have hh := incoming_time hv
    rcases (incident he).resolve_left hn with rfl | h
    · change priority (inLink v) < 2 * v.2.val + 1
      omega
    omega
  last v hv e he hn := by
    have hh := incoming_time hv
    change priority e < 2 * v.2.val + 1
    rcases incident he with rfl | h | h
    · omega
    · exact False.elim (hn h)
    omega

end LGT.SquareTorus.Tile

end

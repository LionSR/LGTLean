/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Step
import LGTLean.Gauge.Sweep.Layout
import LGTLean.Gauge.Lattices.SquareTorus

/-!
# A blocked square torus retaining its grid of boundary vertices

Use the lower left horizontal link of each block as its pivot. Keep
the two independent global controls on the positive seam crossings.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r

/-- Index the two controls by the direction of a seam crossing. -/
def marker (e : ℰ) : Option Bool :=
  if e.2 then if e.1.2 + 1 = 0 then some true else none
  else if e.1.1 + 1 = 0 then some false else none

open scoped Classical in
/-- The boundary grid contains both the first and the last coordinate
of each interval in either direction. -/
def tiles (L r : ℕ) [NeZero L] :
    Layout (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) (Axis L r × Axis L r) Bool where
  graph := squareTorus L
  root := (0, 0)
  mark := marker
  owner v := (index r v.1, index r v.2)
  core := univ.filter fun v ↦ Side r v.1 ∨ Side r v.2
  pivot i := ((low i.1, low i.2), false)

local notation "ℓ" => tiles L r

variable {v : ZMod L × ZMod L} {i : Axis L r × Axis L r}

@[simp] theorem core : v ∈ (ℓ).core ↔ Side r v.1 ∨ Side r v.2 := by simp [tiles]

@[simp] theorem bank :
    v ∈ (ℓ).bank i ↔ (Side r v.1 ∨ Side r v.2) ∧ index r v.1 = i.1 ∧ index r v.2 = i.2 := by
  rw [Layout.mem_bank, core]
  exact and_congr_right fun _ ↦ Prod.ext_iff

theorem valid (hr : 0 < r) : (ℓ).Valid := by
  constructor
  · intro i
    change (index r (low i.1), index r (low i.2)) = _
    rw [low_index hr, low_index hr]
  · intro i
    exact ⟨core.2 (.inl (side_low hr i.1)), core.2 (.inr (side_low hr i.2))⟩
  rintro ⟨⟨x, y⟩, b⟩ he
  cases b
  · obtain ⟨h0, h⟩ := (step_sides hr x).resolve_right
      (fun hh ↦ he ⟨core.2 (.inl hh.1), core.2 (.inl hh.2)⟩)
    exact ⟨Prod.ext h.symm rfl, fun m hm ↦ by simp [tiles, marker, h0] at hm⟩
  obtain ⟨h0, h⟩ := (step_sides hr y).resolve_right
    (fun hh ↦ he ⟨core.2 (.inr hh.1), core.2 (.inr hh.2)⟩)
  exact ⟨Prod.ext rfl h.symm, fun m hm ↦ by simp [tiles, marker, h0] at hm⟩

end LGT.SquareTorus.Tile

end

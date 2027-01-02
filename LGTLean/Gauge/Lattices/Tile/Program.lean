/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.LayoutTree
import LGTLean.Gauge.Sweep.Frame
import LGTLean.Gauge.Lattices.Tile.Width
import LGTLean.Gauge.Lattices.Tile.Root
import LGTLean.Gauge.Lattices.Tile.Connectivity
import LGTLean.Gauge.Sweep.Closure

/-!
# The square-torus sweep at one contact per neighboring pair

With `B` blocks, one attachment per nonpivot site costs `2 L² - B`.
The entire boundary operation, including the winding controls and
clearing the pivot buffers, uses at most `2 B` two-site gates.
-/

open Finset LGT.GaugeSweep ManyBody.Routing
open LGT.SquareTorus.Tile.Grid

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r
local notation "𝓂" => (L - 1) / r


variable (G : Type) [Group G]

theorem perimeter (hr : 0 < r) (hm : 0 < 𝓂) :
    Path ((ℓ).Small (capacity r)) ((ℓ).agrees (G := G))
      (2 * (𝓂 + 1) ^ 2) (ℓ).loaded (ℓ).readyLinks := by
  have h := grid_tree hr hm
  have hh := (early_flow h.toSeams).close G h.tree (room hr) (rooted hr).1 (connected hr)
    (local_plain hm) (Grid.disjoint h) (contacts hr hm)
  refine hh.mono ?_
  rw [h.tree.size, Fintype.card_prod, Fintype.card_fin, ← sq]
  have ht : 0 < (𝓂 + 1) ^ 2 := by positivity
  omega

theorem program (hr : 0 < r) :
    (ℓ).Route G (capacity r) (2 * L ^ 2 + (𝓂 + 1) ^ 2)
      ((timing L hr).running ∅) Layout.output := by
  have hb : 0 < capacity r := by unfold capacity; omega
  by_cases hm : 0 < 𝓂
  · refine (Layout.route_of_boundary G (valid hr) (width hr) hb (room hr) readable
      (perimeter G hr hm)).mono ?_
    have he := (valid (L := L) hr).outputs
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin, ← sq] at he
    omega
  have hs : Subsingleton (Axis L r) := ⟨fun i j ↦ Fin.ext (by omega)⟩
  have hh : ∀ d, ∃ e, (ℓ).mark e = some d := by
    intro d
    obtain ⟨e, _, he, _⟩ := readable (L := L) (r := r) d
    exact ⟨_, he⟩
  refine (Layout.Timing.route_one G (valid hr) (width hr) hb (rooted hr).1
    (connected hr) hh (fun i ↦ (room hr).fits (i := i) (empty_subset _) _ Subset.rfl)).mono ?_
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, ← sq]
  omega

end LGT.SquareTorus.Tile

end

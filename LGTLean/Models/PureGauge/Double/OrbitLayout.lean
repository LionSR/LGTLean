/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.OrbitWave
import LGTLean.Gauge.Lattices.Tile.Layout
import LGTLean.Net.Routing.Clean
import LGTLean.Models.PureGauge.Double.Coordinates

/-!
# The blocked lattice generates exactly the rooted gauge orbits

The input pair lives in one physical register. Its values are
recovered as holonomies even before imposing commutation.
-/

open Finset LGT.GroupElement LGT.QuantumDouble.TreeRegisters LGT.SquareTorus.Tile ManyBody.Routing

noncomputable section

namespace LGT.QuantumDouble

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

local notation "ℓ" => tiles L r

theorem tile_result (x : (ℓ).Input G) :
    (ℓ).result x = gaugeAct (Λ := squareTorus L) x.1.val
      (windingConfig (x.2 false) (x.2 true)) := by
  funext e
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;>
    simp only [GaugeSweep.Layout.result, GaugeSweep.Layout.initial, tiles, marker,
      gaugeAct, windingConfig, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> rfl

theorem tile_result_winding (x : (ℓ).Input G) :
    winding ((ℓ).result x) = (x.2 false, x.2 true) := by
  have h : x.1.val (0, 0) = 1 := x.1.property
  simp [tile_result, winding_gaugeAct, winding_windingConfig, h]

theorem tile_wave (f : G × G → ℂ) :
    ImageWave (ℓ).result Prod.snd (fun z ↦ f (z false, z true)) (orbitWave L f) := by
  constructor
  · intro x
    have hp : FlatAway (-1, -1) ((ℓ).result x) := by
      rw [tile_result]
      exact (winding_puncture (x.2 false, x.2 true)).gauge _
    rw [orbitWave_apply hp, tile_result_winding]
  intro y hy
  have ht : (treeGauge y)⁻¹ ((ℓ).root) = 1 := by simp [tiles, treeGauge]
  refine ⟨(⟨_, ht⟩, fun d ↦ if d then (winding y).2 else (winding y).1), ?_⟩
  rw [tile_result]
  change gaugeAct (Λ := squareTorus L) (treeGauge y)⁻¹
    (windingConfig (winding y).1 (winding y).2) = y
  rw [← (orbitWave_support hy).tree, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]

end LGT.QuantumDouble

end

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
# The configurations computed by the program on a tiled torus

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For a gauge transformation `k` with `k (0, 0) = 1` and two group elements
`c false`, `c true`, the program for the layout `LGT.SquareTorus.Tile.tiles L r`, a division of the
torus into tiles of side `r`, computes on each link `e` the value `k (src e) * c m * (k (dst e))⁻¹`.
Here the factor `c m` appears only on the horizontal links that end in the column `0`, with
`m = false`, and on the vertical links that end in the row `0`, with `m = true`.

The resulting configuration is the gauge transform by `k` of `windingConfig (c false) (c true)`, and
its windings, the products along the row `y = 0` and the column `x = 0`, are `c false` and `c true`.
The configurations of this form are exactly those that are flat at all plaquettes except possibly
`(-1, -1)`. So the function `LGT.QuantumDouble.orbitWave L f` has the value `f (c false, c true)` at
the result of the program for `(k, c)`, and vanishes at configurations that are not a result. This
is the condition `ManyBody.Routing.ImageWave`, from which a circuit for the program gives a
preparation of `orbitWave L f`.

## Main results

* `LGT.QuantumDouble.tile_result`, `LGT.QuantumDouble.tile_result_winding`: the result and its
  windings.
* `LGT.QuantumDouble.tile_wave`: the condition for `orbitWave L f`.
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

/-- The result of the program for the input `x = (k, c)` is the gauge transform of
`windingConfig (c false) (c true)` by `k`. -/
theorem tile_result (x : (ℓ).Input G) :
    (ℓ).result x = gaugeAct (Λ := squareTorus L) x.1.val
      (windingConfig (x.2 false) (x.2 true)) := by
  funext e
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;>
    simp only [GaugeSweep.Layout.result, GaugeSweep.Layout.initial, tiles, marker,
      gaugeAct, windingConfig, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> rfl

/-- The windings of the result for the input `(k, c)` are `c false` and `c true`. -/
theorem tile_result_winding (x : (ℓ).Input G) :
    winding ((ℓ).result x) = (x.2 false, x.2 true) := by
  have h : x.1.val (0, 0) = 1 := x.1.property
  simp [tile_result, winding_gaugeAct, winding_windingConfig, h]

/-- The function `orbitWave L f` has the value `f (c false, c true)` at the result for the input
`(k, c)`, and vanishes at every configuration that is not the result of some input. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.MemoryEncoder
import LGTLean.Gauge.Lattices.Tile.RowWidth

/-!
# Preparation of the ground states with `2 L² - 1` gates

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

At each link there is a register for `2 L` elements of `G`. Gates act on two registers at arbitrary
distance with cost one, and on one register at no cost. There is a single unitary circuit with at
most `2 L² - 1` gates which maps, for every ground state `v`, a product vector to `v`, with all but
one of the symbols in each register equal to `1`. The product vector depends on `v` only in one
factor, through the function `(a, b) ↦ v (windingConfig a b)` of the two windings. As there are
`2 L²` links, `2 L² - 1` gates are the minimum needed to connect all registers.

The circuit computes the values of all links row by row from a gauge transformation which is `1` at
the vertex `(0, -1)` and from two windings (`LGT.SquareTorus.Tile.Rim.loop`). Since the root is not
the origin, a flat configuration is obtained with windings conjugated by a group element, which does
not change the value of a ground function.

## Main definitions

* `LGT.QuantumDouble.rowInput`: the product vector.

## Main results

* `LGT.QuantumDouble.rim_wave`: the ground functions in terms of the inputs of the program.
* `LGT.QuantumDouble.exists_row_encoder`: the circuit.
-/

open Finset LGT.GroupElement LGT.QuantumDouble.TreeRegisters LGT.SquareTorus.Tile ManyBody.Routing
open Matrix ManyBody QuantumCircuit

noncomputable section

namespace LGT.QuantumDouble

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

local notation "ℓ" => Rim.loop L

/-- The configuration computed from the input `x = (k, c)` is the gauge transform of
`windingConfig (c false) (c true)` by `k`. -/
theorem rim_result (x : (ℓ).Input G) :
    (ℓ).result x = gaugeAct (Λ := squareTorus L) x.1.val
      (windingConfig (x.2 false) (x.2 true)) := by
  funext e
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;>
    simp only [GaugeSweep.Layout.result, GaugeSweep.Layout.initial, Rim.loop, marker,
      gaugeAct, windingConfig, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> rfl

/-- A ground function `v` has the value `v (windingConfig (c false) (c true))` at the configuration
computed from the input `(k, c)`, and vanishes at every configuration that is not computed from some
input. -/
theorem rim_wave {v : (ℰ → G) → ℂ} (hv : IsGround v) :
    ImageWave (ℓ).result Prod.snd (fun z ↦ v (windingConfig (z false) (z true))) v := by
  refine ⟨fun x ↦ (congrArg v (rim_result x)).trans (hv.gauge _ _), ?_⟩
  intro y hy
  let k := (treeGauge y)⁻¹
  let a := k (ℓ).root
  let c : 𝒱 → G := fun _ ↦ a
  let f : Bool → G := fun d ↦ a * (if d then (winding y).2 else (winding y).1) * a⁻¹
  have hr : (k * c⁻¹) (ℓ).root = 1 := mul_inv_cancel a
  refine ⟨(⟨_, hr⟩, f), ?_⟩
  rw [rim_result]
  change gaugeAct (Λ := squareTorus L) (k * c⁻¹)
    (windingConfig (a * (winding y).1 * a⁻¹) (a * (winding y).2 * a⁻¹)) = y
  rw [← gaugeAct_const_windingConfig, gaugeAct_gaugeAct]
  change gaugeAct (Λ := squareTorus L) (k * c⁻¹ * c) _ = _
  rw [inv_mul_cancel_right, ← gaugeAct_treeGauge (hv.flat _ hy), gaugeAct_gaugeAct]
  simp only [k, inv_mul_cancel, gaugeAct_one]

variable [Fintype G] [DecidableEq G]

/-- The input vector for the function `f` of the two windings: a product over the registers in which
only one factor depends on `f`. -/
def rowInput (L : ℕ) [NeZero L] (f : G × G → ℂ) :=
  (Rim.pass L).feed (2 * L) (fun z ↦ f (z false, z true))

local notation "𝕐" => (fun _ : ℰ ↦ Fin (2 * L) → G)

variable (L G) in
/-- **A unitary encoder with the least number of gates.** For every finite group there is one
unitary circuit with at most `2 L² - 1` gates on two registers, each holding `2 L` group
elements, that maps the product vector `rowInput L f` with
`f (a, b) = v (windingConfig a b)` to `v`, with the additional symbols equal to `1`, for
every ground state `v`. -/
theorem exists_row_encoder :
    ∃ c : UnitaryCircuit (pairs ℰ) 𝕐, c.gateCount ≤ 2 * L ^ 2 - 1 ∧
      ∀ v ∈ 𝓦, c.op *ᵥ rowInput L (fun i : G × G ↦ v (windingConfig i.1 i.2)) =
        clean (2 * L) v.ofLp := by
  obtain ⟨c, hc, he⟩ := GaugeSweep.Layout.Timing.compile_route Rim.valid Rim.width
    (by have := NeZero.pos L; omega) (Rim.route G (L := L))
  exact ⟨c, hc, fun _ hv ↦ (he _ _).2 (rim_wave (mem_doubleCode.1 hv))⟩

end LGT.QuantumDouble

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.MemoryEncoder
import LGTLean.Gauge.Lattices.Tile.RowWidth

/-!
# Connectivity-optimal two-site encoding with linear local memory

Retain the closing row on the torus, sweeping the other rows with
a single moving buffer. The first row of vertical links consumes
one winding value immediately. The other winding value survives
until closure.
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

theorem rim_result (x : (ℓ).Input G) :
    (ℓ).result x = gaugeAct (Λ := squareTorus L) x.1.val
      (windingConfig (x.2 false) (x.2 true)) := by
  funext e
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;>
    simp only [GaugeSweep.Layout.result, GaugeSweep.Layout.initial, Rim.loop, marker,
      gaugeAct, windingConfig, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> rfl

/-- Change the tree root to the retained row. The change conjugates
the two input symbols together. -/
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

/-- A product input, with both winding values inserted in the pivot factor. -/
def rowInput (L : ℕ) [NeZero L] (f : G × G → ℂ) :=
  (Rim.pass L).feed (2 * L) (fun z ↦ f (z false, z true))

local notation "𝕐" => (fun _ : ℰ ↦ Fin (2 * L) → G)

variable (L G) in
/-- **Exactly the connectivity budget.** A fixed unitary simultaneously
prepares all ground states with at most `2 L² - 1` two-site gates.
It uses at most `2L` symbols at any site. -/
theorem exists_row_encoder :
    ∃ c : UnitaryCircuit (pairs ℰ) 𝕐, c.gateCount ≤ 2 * L ^ 2 - 1 ∧
      ∀ v ∈ 𝓦, c.op *ᵥ rowInput L (fun i : G × G ↦ v (windingConfig i.1 i.2)) =
        clean (2 * L) v.ofLp := by
  obtain ⟨c, hc, he⟩ := GaugeSweep.Layout.Timing.compile_route Rim.valid Rim.width
    (by have := NeZero.pos L; omega) (Rim.route G (L := L))
  exact ⟨c, hc, fun _ hv ↦ (he _ _).2 (rim_wave (mem_doubleCode.1 hv))⟩

end LGT.QuantumDouble

end

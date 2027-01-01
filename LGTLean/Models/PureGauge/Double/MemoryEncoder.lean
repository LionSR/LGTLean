/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.OrbitLayout
import LGTLean.Gauge.Lattices.Tile.Program

/-!
# A two-site encoder with inverse-square excess work

There are `N = 2 L²` physical links and one register, of at most
`max 5 (6r-2)` group symbols, per link. A single unitary works for every
pair of winding values in superposition. The charged interactions
are two-site gates with unrestricted distance. One-site operations
are free. Every auxiliary slot is cleared.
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

variable [Fintype G]

/-- Number of group symbols per register. -/
def sweepWidth (r : ℕ) := capacity r

/-- Gate budget, including the leading coefficient one on `2L²`. -/
def sweepWork (L r : ℕ) := 2 * L ^ 2 + ((L - 1) / r + 1) ^ 2

/-- A product over the link sites. Only the factor at the pivot of
the home block depends on the logical pair. -/
def sweepInput (L : ℕ) [NeZero L] (hr : 0 < r) (f : G × G → ℂ) :=
  (timing L hr).feed (sweepWidth r) (fun z ↦ f (z false, z true))

variable [DecidableEq G]

local notation "𝕐" => (fun _ : ℰ ↦ Fin (sweepWidth r) → G)

/-- The coherent encoding contract even on pairs that do not commute. -/
def SweepEncoder (hr : 0 < r) (c : UnitaryCircuit (pairs ℰ) 𝕐) : Prop :=
  c.gateCount ≤ sweepWork L r ∧
  ∀ f : G × G → ℂ, c.op *ᵥ sweepInput L hr f = clean (sweepWidth r) (orbitWave L f)

variable (L G) in
/-- **Deterministic two-site encoder, arbitrary finite group.** The
excess above connectivity is at most `ceil(L/r)² + 1`. Works on all
tori, including partial blocks and an arbitrary last row or column. -/
theorem exists_memory_encoder (hr : 0 < r) :
    ∃ c : UnitaryCircuit (pairs ℰ) 𝕐, SweepEncoder hr c := by
  have hb : 0 < capacity r := by unfold capacity; omega
  obtain ⟨c, hc, he⟩ := GaugeSweep.Layout.Timing.compile_route (valid hr) (width hr)
    hb (program G (L := L) hr)
  exact ⟨c, hc, fun f ↦ (he _ _).2 (tile_wave f)⟩

variable {hr : 0 < r} {c : UnitaryCircuit (pairs ((ZMod L × ZMod L) × Bool))
  (fun _ ↦ Fin (sweepWidth r) → G)}

/-- The adjoint recovers the product input exactly. -/
theorem SweepEncoder.decode (h : SweepEncoder hr c) (f : G × G → ℂ) :
    c.adjoint.op *ᵥ clean (sweepWidth r) (orbitWave L f) = sweepInput L hr f := by
  rw [← h.2, UnitaryCircuit.op_adjoint, mulVec_mulVec, c.conjTranspose_op_mul_op, one_mulVec]

theorem SweepEncoder.ground (h : SweepEncoder hr c) (v : 𝓚) :
    v ∈ 𝓦 ↔ ∃ f : G × G → ℂ, IsLogical f ∧
      c.op *ᵥ sweepInput L hr f = clean (sweepWidth r) v.ofLp := by
  rw [mem_doubleCode]
  constructor
  · intro hv
    refine ⟨_, IsGround.logical hv, ?_⟩
    rw [h.2, ← orbitWave_complete hv]
  rintro ⟨f, hf, he⟩
  have hb : 0 < sweepWidth r := by unfold sweepWidth capacity; omega
  rw [h.2] at he
  have hh : orbitWave L f = v.ofLp := by
    funext y
    simpa only [clean_embed hb] using congrFun he (embed (sweepWidth r) y)
  rw [← hh]
  exact orbitWave_ground.2 hf

end LGT.QuantumDouble

end

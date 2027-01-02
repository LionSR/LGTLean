/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.OrbitLayout
import LGTLean.Gauge.Lattices.Tile.Program

/-!
# Preparation of ground states with few gates and bounded memory

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

At each link there is a register for `b` elements of `G`. Gates act on two registers at arbitrary
distance with cost one, and on one register at no cost. For `r ≥ 1` and `b = max 5 (6 r - 2)` there
is a single unitary circuit with at most

    2 L² + ⌈L / r⌉ ^ 2

gates, which maps the product vector `sweepInput L hr f` to the vector `orbitWave L f`, with all but
one of the symbols in each register equal to `1`, for every function `f` of two group elements. Here
`orbitWave L f` has the value `f (winding x)` on the configurations `x` that are flat at all
plaquettes except possibly `(-1, -1)`, and `0` elsewhere. For the functions `f` that vanish on
noncommuting pairs and are invariant under simultaneous conjugation these are exactly the ground
functions. Only one factor of the product vector depends on `f`. At least `2 L² - 1` gates are
needed to connect all registers.

The circuit computes the configuration on the torus divided into tiles of side `r`, where the gauges
inside a tile are stored only as long as they are needed (`LGTLean.Gauge.Lattices.Tile.Program`).

## Main results

* `LGT.QuantumDouble.exists_memory_encoder`: the circuit exists.
* `LGT.QuantumDouble.SweepEncoder.ground`: the ground space as an image.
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

/-- The number `max 5 (6 r - 2)` of group elements that the register at each link can hold. -/
def sweepWidth (r : ℕ) := capacity r

/-- The bound `2 L² + ((L - 1) / r + 1) ^ 2` on the number of gates on two registers. -/
def sweepWork (L r : ℕ) := 2 * L ^ 2 + ((L - 1) / r + 1) ^ 2

/-- The input vector for the function `f` of two group elements: a product over the registers in
which only one factor depends on `f`. -/
def sweepInput (L : ℕ) [NeZero L] (hr : 0 < r) (f : G × G → ℂ) :=
  (timing L hr).feed (sweepWidth r) (fun z ↦ f (z false, z true))

variable [DecidableEq G]

local notation "𝕐" => (fun _ : ℰ ↦ Fin (sweepWidth r) → G)

/-- The unitary circuit `c` has at most `sweepWork L r` gates and maps `sweepInput L hr f` to
`orbitWave L f`, with the additional symbols in all registers equal to `1`, for every function `f`
of two group elements. -/
def SweepEncoder (hr : 0 < r) (c : UnitaryCircuit (pairs ℰ) 𝕐) : Prop :=
  c.gateCount ≤ sweepWork L r ∧
  ∀ f : G × G → ℂ, c.op *ᵥ sweepInput L hr f = clean (sweepWidth r) (orbitWave L f)

variable (L G) in
/-- **A unitary encoder with bounded memory.** For every finite group, every `L` and `r ≥ 1`,
there is a unitary circuit with at most `2 L² + ((L - 1) / r + 1) ^ 2` gates on two
registers, each holding `max 5 (6 r - 2)` group elements, which maps `sweepInput L hr f` to
`orbitWave L f` for all functions `f` of two group elements. -/
theorem exists_memory_encoder (hr : 0 < r) :
    ∃ c : UnitaryCircuit (pairs ℰ) 𝕐, SweepEncoder hr c := by
  have hb : 0 < capacity r := by unfold capacity; omega
  obtain ⟨c, hc, he⟩ := GaugeSweep.Layout.Timing.compile_route (valid hr) (width hr)
    hb (program G (L := L) hr)
  exact ⟨c, hc, fun f ↦ (he _ _).2 (tile_wave f)⟩

variable {hr : 0 < r} {c : UnitaryCircuit (pairs ((ZMod L × ZMod L) × Bool))
  (fun _ ↦ Fin (sweepWidth r) → G)}

/-- The adjoint of the circuit maps `orbitWave L f` back to the product vector
`sweepInput L hr f`. -/
theorem SweepEncoder.decode (h : SweepEncoder hr c) (f : G × G → ℂ) :
    c.adjoint.op *ᵥ clean (sweepWidth r) (orbitWave L f) = sweepInput L hr f := by
  rw [← h.2, UnitaryCircuit.op_adjoint, mulVec_mulVec, c.conjTranspose_op_mul_op, one_mulVec]

/-- A vector is in the ground space if and only if, with the additional symbols equal to `1`, it
is the image of `sweepInput L hr f` for a function `f` that vanishes on noncommuting pairs
and is invariant under simultaneous conjugation. -/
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

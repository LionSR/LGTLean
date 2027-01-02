/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.PairDecoder
import LGTLean.Models.PureGauge.Double.Coordinates
import LGTLean.Models.PureGauge.DoublePreparation

/-!
# Preparation of the ground states of a quantum double with two-site gates

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

A ground state `v` is determined by the function `f (a, b) = v (windingConfig a b)` of its two
windings, which vanishes on noncommuting pairs and is invariant under simultaneous conjugation
(`TreeRegisters.IsLogical f`). The vector `TreeRegisters.cornerWave L f` has the state `f` on the
two links at the vertex `(-1, -1)`, the uniform superposition on the links of the standard spanning
tree, and the basis state `1` on the other links, up to normalization.

A unitary circuit `c` on the link registers, without additional registers, is called a
`PairEncoder k c` if its adjoint realizes the map `decode` and its depth and gate count are at most
`pairDepth L k = 4 + 3 ((L - 1) / 2 ^ k + 2 k)` and `pairWork L k ≤ 4 L² + 4 L - 4`. Then the ground
space is exactly the set of the vectors `c (cornerWave L f)` with such functions `f`. Such a circuit
exists for every finite group with gates on pairs of links whose starting points have distance at
most `t`, if `2 ≤ t` and `2 ^ k ≤ t`. With one more gate, on the two links at `(-1, -1)`, every
ground state is prepared from a product vector.

## Main definitions

* `LGT.QuantumDouble.PairEncoder`.

## Main results

* `LGT.QuantumDouble.PairEncoder.ground`: the ground space as the image of the input vectors.
* `LGT.QuantumDouble.exists_pair_encoder`: existence.
* `LGT.QuantumDouble.pair_prepare`: preparation of one ground state from a product vector.
-/

open Finset LGT.GroupElement LGT.QuantumDouble.TreeRegisters ManyBody.Routing ManyBody.Reversible
open Matrix QuantumCircuit ManyBody LGT.AbelianDuality ManyBody.SpectralFlow.Regional
open LGT.QuantumDouble.TreeRegisters.Seam LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit.UnitaryCircuit

noncomputable section

namespace LGT.QuantumDouble

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
variable [Fintype G] [DecidableEq G] {k t : ℕ}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

/-- The unitary circuit `c` has depth at most `pairDepth L k` and at most `pairWork L k` gates,
and its adjoint maps the basis vector of a configuration `x` to that of `decode x`, without
phases. -/
structure PairEncoder (k : ℕ) (c : UnitaryCircuit Γ 𝕏) : Prop where
  /-- The bound on the depth. -/
  depth : c.depth ≤ pairDepth L k
  /-- The bound on the number of gates. -/
  work : c.gateCount ≤ pairWork L k
  /-- The adjoint of the circuit realizes the map `decode` on the basis vectors. -/
  action : Implements c.adjoint.op decode

variable {c : UnitaryCircuit Γ (fun _ ↦ G)}

/-- A vector is in the ground space if and only if it is the image under the circuit of
`cornerWave L f` for a function `f` of the windings that vanishes on noncommuting pairs and
is invariant under simultaneous conjugation. -/
theorem PairEncoder.ground (h : PairEncoder k c) (v : 𝓚) :
    v ∈ 𝓦 ↔ ∃ f : G × G → ℂ, IsLogical f ∧ c.op *ᵥ cornerWave L f = v.ofLp := by
  rw [mem_doubleCode]
  have ha (f : G × G → ℂ) : c.op *ᵥ cornerWave L f = cornerWave L f ∘ decode := by
    simpa only [op_adjoint, conjTranspose_conjTranspose] using h.action (cornerWave L f)
  constructor
  · intro hv
    exact ⟨_, IsGround.logical hv, (ha _).trans (IsGround.encode hv).symm⟩
  rintro ⟨f, hf, he⟩
  rw [← he, ha]
  exact cornerWave_ground hf

/-- A vector is in the ground space if and only if the adjoint circuit maps it to
`cornerWave L f` for a function `f` of the windings that vanishes on noncommuting pairs and
is invariant under simultaneous conjugation. -/
theorem PairEncoder.extract (h : PairEncoder k c) (v : 𝓚) :
    v ∈ 𝓦 ↔ ∃ f : G × G → ℂ, IsLogical f ∧ c.adjoint.op *ᵥ v.ofLp = cornerWave L f := by
  rw [h.ground]
  constructor
  · rintro ⟨f, hf, he⟩
    exact ⟨f, hf, by rw [← he, op_adjoint, mulVec_mulVec, conjTranspose_op_mul_op, one_mulVec]⟩
  rintro ⟨f, hf, he⟩
  exact ⟨f, hf, by rw [← he, op_adjoint, mulVec_mulVec, op_mul_conjTranspose_op, one_mulVec]⟩

variable (G) in
/-- If every pair of links at distance at most `t` is allowed as a gate of cost at most one,
`t ≥ 2` and `2 ^ k ≤ t`, then there is a circuit `c` with `PairEncoder k c`. -/
theorem pair_encode (hΓ : HasBlocks Γ (Pair (near t))) (h2 : 2 ≤ t) (ht : 2 ^ k ≤ t) :
    ∃ c : UnitaryCircuit Γ 𝕏, PairEncoder k c := by
  obtain ⟨c, hd, hg, hc⟩ := decode_cost (G := G) hΓ h2 ht
  refine ⟨c.adjoint, (depth_adjoint _).trans_le hd, (gateCount_adjoint _).trans_le hg, ?_⟩
  rwa [op_adjoint, op_adjoint, conjTranspose_conjTranspose]

variable (L G) in
/-- **A unitary encoder on the link registers.** For every finite group, `t ≥ 2` and `2 ^ k ≤ t`,
there is a unitary circuit with gates on pairs of links at distance at most `t`, without additional
registers, of depth at most `4 + 3 ((L - 1) / 2 ^ k + 2 k)` and with at most `4 L² + 4 L - 4` gates,
which maps the vectors `cornerWave L f`, for the functions `f` with `IsLogical f`, to the ground
states. -/
theorem exists_pair_encoder (h2 : 2 ≤ t) (ht : 2 ^ k ≤ t) :
    ∃ c : UnitaryCircuit (couplings (near (L := L) t)) 𝕏, PairEncoder k c :=
  pair_encode G (hasCouplings _) h2 ht

/-- For `t ≥ 2` and `2 ^ k ≤ t` every ground state is the image of a product vector under a unitary
circuit with gates on pairs of links at distance at most `t`, of depth at most `pairDepth L k + 1`
and with at most `pairWork L k + 1` gates. -/
theorem pair_prepare (hΓ : HasBlocks Γ (Pair (near t))) (h2 : 2 ≤ t) (ht : 2 ^ k ≤ t)
    {v : 𝓚} (hv : v ∈ 𝓦) :
    ∃ c : UnitaryCircuit Γ 𝕏, c.depth ≤ pairDepth L k + 1 ∧
      c.gateCount ≤ pairWork L k + 1 ∧
      ∃ p : ℰ → G → ℂ, v.ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i) := by
  obtain ⟨c, hc⟩ := pair_encode G hΓ h2 ht
  obtain ⟨f, _, he⟩ := (hc.ground v).1 hv
  have hP : Pair (near t) (controls L) :=
    ⟨corner L false, corner L true,
      controls_small L t _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_singleton_self _)), rfl⟩
  obtain ⟨b, -, bd, bg, p, hp⟩ := Registers.prepare hΓ hP
    (controls_nonempty L) (cornerWave_mem f)
  refine ⟨b.comp c, ?_, ?_, p, ?_⟩
  · rw [depth_comp, add_comm]
    exact Nat.add_le_add hc.depth bd
  · rw [gateCount_comp, add_comm]
    exact Nat.add_le_add hc.work bg
  rw [op_comp, ← mulVec_mulVec, ← hp, he]

end LGT.QuantumDouble

end

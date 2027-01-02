/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.PairDecoder
import LGTLean.Models.PureGauge.Double.Coordinates
import LGTLean.Models.PureGauge.DoublePreparation

/-!
# Coherent quantum-double encoders with no extra memory

A single binary unitary implements the logical map for every
superposition. The parameters specify maximum gate range and
the number of rounds of halving.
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

/-- Both directions of a common encoder. The phase convention is
fixed even on superpositions of winding pairs. -/
structure PairEncoder (k : ℕ) (c : UnitaryCircuit Γ 𝕏) : Prop where
  depth : c.depth ≤ pairDepth L k
  work : c.gateCount ≤ pairWork L k
  action : Implements c.adjoint.op decode

variable {c : UnitaryCircuit Γ (fun _ ↦ G)}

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

theorem PairEncoder.extract (h : PairEncoder k c) (v : 𝓚) :
    v ∈ 𝓦 ↔ ∃ f : G × G → ℂ, IsLogical f ∧ c.adjoint.op *ᵥ v.ofLp = cornerWave L f := by
  rw [h.ground]
  constructor
  · rintro ⟨f, hf, he⟩
    exact ⟨f, hf, by rw [← he, op_adjoint, mulVec_mulVec, conjTranspose_op_mul_op, one_mulVec]⟩
  rintro ⟨f, hf, he⟩
  exact ⟨f, hf, by rw [← he, op_adjoint, mulVec_mulVec, op_mul_conjTranspose_op, one_mulVec]⟩

variable (G) in
theorem pair_encode (hΓ : HasBlocks Γ (Pair (near t))) (h2 : 2 ≤ t) (ht : 2 ^ k ≤ t) :
    ∃ c : UnitaryCircuit Γ 𝕏, PairEncoder k c := by
  obtain ⟨c, hd, hg, hc⟩ := decode_cost (G := G) hΓ h2 ht
  refine ⟨c.adjoint, (depth_adjoint _).trans_le hd, (gateCount_adjoint _).trans_le hg, ?_⟩
  rwa [op_adjoint, op_adjoint, conjTranspose_conjTranspose]

variable (L G) in
/-- **No-ancilla quantum-double encoder.** Work linear in link count,
depth linear in `k + L/2^k`, gates between only two registers at
distance at most `t`. This includes the nonabelian model. -/
theorem exists_pair_encoder (h2 : 2 ≤ t) (ht : 2 ^ k ≤ t) :
    ∃ c : UnitaryCircuit (couplings (near (L := L) t)) 𝕏, PairEncoder k c :=
  pair_encode G (hasCouplings _) h2 ht

/-- **State preparation** from product inputs. The logical state
requires at most one additional gate at the corner. -/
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

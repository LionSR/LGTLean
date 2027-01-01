/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.DoubleLogic

/-!
# A circuit-coordinate equivalence for the quantum double

A single circuit serves the entire ground space of the finite-group model.
Its inverse unitarily extracts the logical corner state. No other degrees
of freedom carry any logical information.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional QuantumCircuit.UnitaryCircuit
open LGT.QuantumDouble.TreeRegisters.Seam

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {G : Type} [Group G]

omit [NeZero L] in
theorem pins_tree (i : G × G) {e : ℰ} (he : e ∈ squareTorusTreeLinks) :
    pins L i e = 1 :=
  ite_eq_right fun h ↦ corner_not_tree e.2 (h ▸ he)

omit [NeZero L] in
theorem background_pins (i : G × G) : background (pins L i) = pins L i := by
  funext e
  by_cases he : e ∈ squareTorusTreeLinks
  · rw [background, ite_eq_left he, pins_tree i he]
  · rw [background, ite_eq_right he]

variable [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem cornerWave_pins (f : G × G → ℂ) (i : G × G) : cornerWave L f (pins L i) = f i := by
  rw [cornerWave, background_pins, pair_pins, ite_eq_left rfl]

omit [Fintype G] in
theorem cornerWave_injective : Function.Injective (cornerWave L (G := G)) := by
  intro f g he
  funext i
  rw [← cornerWave_pins (L := L) f i, he, cornerWave_pins]

variable {U : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ}

theorem decode_ground (h : Implements U decode) (hU : U ∈ unitaryGroup _ ℂ)
    (ψ : PureState ℂ G 𝒱 ℰ) :
    ψ ∈ quantumDoubleGroundSpace ℂ G (squareTorus L) (squareTorusPlaquettes L) ↔
      ∃ f : G × G → ℂ, IsLogical f ∧ U *ᵥ amplitudes ψ = cornerWave L f := by
  rw [ground_iff]
  constructor
  · intro hv
    refine ⟨_, hv.logical, ?_⟩
    nth_rw 1 [hv.encode]
    rw [← h, mulVec_mulVec, show U * Uᴴ = 1 from hU.2, one_mulVec]
  · rintro ⟨f, hf, he⟩
    have hg := cornerWave_ground (L := L) hf
    rwa [← he, ← h, mulVec_mulVec, show Uᴴ * U = 1 from hU.1, one_mulVec] at hg

theorem encode_logical (h : Implements U decode) (hU : U ∈ unitaryGroup _ ℂ)
    (f : G × G → ℂ) :
    amplitudes.symm (Uᴴ *ᵥ cornerWave L f) ∈
      quantumDoubleGroundSpace ℂ G (squareTorus L) (squareTorusPlaquettes L) ↔ IsLogical f := by
  rw [decode_ground h hU, LinearEquiv.apply_symm_apply, mulVec_mulVec,
    show U * Uᴴ = 1 from hU.2, one_mulVec]
  exact ⟨fun ⟨_, hg, he⟩ ↦ (cornerWave_injective he).symm ▸ hg, fun hf ↦ ⟨_, hf, rfl⟩⟩

variable (L G) {r t : ℕ}

/-- **An ancilla-free encoder for the whole ground space.** The same circuit works
in both directions for every input. Its adjoint extracts the two-register state
and restores every spectator to the same product configuration. -/
theorem exists_ground_encoder (hr : 0 < r) (ht : 2 * r + 2 ≤ t) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.depth ≤ 4 * chunks L r ∧ c.gateCount ≤ 2 * chunks L r ^ 2 + 3 * chunks L r ∧
      (∀ f, amplitudes.symm (c.op *ᵥ cornerWave L f) ∈
        quantumDoubleGroundSpace ℂ G (squareTorus L) (squareTorusPlaquettes L) ↔ IsLogical f) ∧
      ∀ ψ, ψ ∈ quantumDoubleGroundSpace ℂ G (squareTorus L) (squareTorusPlaquettes L) ↔
        ∃ f : G × G → ℂ, IsLogical f ∧ c.adjoint.op *ᵥ amplitudes ψ = cornerWave L f := by
  obtain ⟨c, hd, hg, hc⟩ := exists_decoder L G hr ht
  refine ⟨c.adjoint, (depth_adjoint _).trans_le hd, (gateCount_adjoint _).trans_le hg, ?_, ?_⟩
  · rw [op_adjoint]
    exact encode_logical hc c.op_mem_unitaryGroup
  · rw [op_adjoint, op_adjoint, conjTranspose_conjTranspose]
    exact decode_ground hc c.op_mem_unitaryGroup

end LGT.QuantumDouble.TreeRegisters

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Factor
import LGTLean.Net.Readout.Recovery

/-!
# Exact recovery from two crossing cycles

Every row and column give an explicit erasure recovery channel.
The same unitaries work on every logical superposition and recover
all joint states with arbitrary reference systems.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Registers

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
local notation "𝒜" => RegionConfig 𝕏 (tips r)
local notation "𝒝" => ComplConfig 𝕏 (tips r)
local notation "𝒆" => cutEquiv 𝕏 (tips r)

variable [Fintype G] [DecidableEq G]
  {U : Matrix (((ZMod L × ZMod L) × Bool) → G) (((ZMod L × ZMod L) × Bool) → G) ℂ}

/-- The normalized common state of the spectator registers. -/
def residual (r : 𝒱) : EuclideanSpace ℂ (ComplConfig 𝕏 (tips r)) :=
  (‖rest (G := G) r‖ : ℂ)⁻¹ • rest r

omit [DecidableEq G] in
theorem residual_unit (r : 𝒱) : ‖residual (G := G) r‖ = 1 := by
  simp [residual, norm_smul, rest_ne r]

theorem Extracts.exposes (h : Extracts r U) :
    Exposes (tips r) (region r) 𝓦 U (residual r) := by
  refine ⟨tips_subset r, h.support, h.unitary, residual_unit _, fun x hx ↦ ?_⟩
  refine ⟨fun a ↦ x (seed r (labels a)) * (‖rest (G := G) r‖ : ℂ), ?_⟩
  funext y
  rw [h.factor hx, insertKet_mulVec, residual]
  simp [mul_assoc, rest_ne r]

/-- **Recovery from just the cross.** The input to `R` is the partial
trace onto the `4L−2` physical links of the cross. The support condition
is on the actual quantum-double ground space. -/
theorem Extracts.recovery (h : Extracts r U) :
    let R := rebuild (region r) U (residual r)
    IsChannel R ∧ ∀ {A : Type} (ρ : Matrix (A × 𝕐) (A × 𝕐) ℂ), ρ.IsHermitian →
      (∀ a y, WithLp.toLp 2 (fun x ↦ ρ (a, x) y) ∈ 𝓦) →
      idTensorMap R (idTensorMap (retain 𝕏 (region r)) ρ) = ρ :=
  ⟨h.exposes.channel, fun ρ ↦ h.exposes.with_reference ρ⟩

end LGT.QuantumDouble.Cross

end

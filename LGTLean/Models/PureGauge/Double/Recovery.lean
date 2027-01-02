/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Bell
import LGTLean.Net.UniformMarginal.BellSupport
import LGTLean.Models.PureGauge.Double.Coordinates

/-!
# Exact erasure correction for a simultaneous tree

The recovery channel is uniform in the state and in the reference.
It uses the two fixed schedules of the reader, discards one register
and adjoins a fresh entangled pair.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.QuantumDouble.TreeRegisters

noncomputable section

namespace LGT.QuantumDouble.Reader

variable {L : ℕ} [NeZero L] {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝒜" => RegionConfig 𝕏 D
local notation "𝒞" => ComplConfig 𝕏 D

variable [DecidableEq G] (r : Reader D)
  {u v : (((ZMod L × ZMod L) × Bool) → G) → ℂ}

variable [Fintype G]

local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

/-- A channel on matrices, defined even away from the code. -/
def recovery : Matrix 𝒞 𝒞 ℂ →ₗ[ℂ] Matrix (ℰ → G) (ℰ → G) ℂ :=
  BellCut.recover (cutEquiv 𝕏 D) r.readout

theorem channel : IsChannel (r.recovery (G := G)) :=
  BellCut.recover_channel _ _

/-- The physical erasure channel is the partial trace over precisely `D`. -/
theorem erase_transition {x y : 𝓚} (hx : x ∈ 𝓦) (hy : y ∈ 𝓦) :
    r.recovery (BellCut.discard (cutEquiv 𝕏 D) (vecMulVec x.ofLp (star y.ofLp))) =
      vecMulVec x.ofLp (star y.ofLp) :=
  (r.form (mem_doubleCode.1 hx)).recover_transition (r.form (mem_doubleCode.1 hy))

/-- **Recovery with reference.** For each reference value the physical
slice of each column lies in the actual quantum-double code. This is
the support condition on any mixed state of the reference and code. -/
theorem erase_reference {R : Type*}
    (X : Matrix (R × (ℰ → G)) (R × (ℰ → G)) ℂ) (hh : X.IsHermitian)
    (hs : ∀ a y, WithLp.toLp 2 (fun x ↦ X (a, x) y) ∈ 𝓦) :
    idTensorMap r.recovery (idTensorMap (BellCut.discard (cutEquiv 𝕏 D)) X) = X :=
  BellCut.recover_columns _ _ X hh
    (fun a y ↦ ⟨_, r.form (mem_doubleCode.1 (hs a y))⟩)

end LGT.QuantumDouble.Reader

end

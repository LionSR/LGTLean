/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroundWave
import LGTLean.Models.PureGauge.QuantumDoubleTorus

/-!
# The two logical registers of a quantum double

The commuting-pair support condition and simultaneous conjugation
invariance are independent of any choice of decoder.
-/

open Finset LGT.GroupElement

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {G : Type*} [Group G]

/-- The two-register input condition. For an abelian group it is vacuous. -/
structure IsLogical (f : G × G → ℂ) : Prop where
  support : ∀ i, f i ≠ 0 → Commute i.1 i.2
  conjugate : ∀ (h : G) i, f (h * i.1 * h⁻¹, h * i.2 * h⁻¹) = f i

theorem isLogical_of_comm {A : Type*} [CommGroup A] (f : A × A → ℂ) : IsLogical f :=
  ⟨fun _ _ ↦ mul_comm _ _, fun h i ↦ by simp⟩

/-- A ground wave function in the link basis. -/
abbrev IsGround (v : (ℰ → G) → ℂ) := GroundWave (squareTorusPlaquettes L) v

theorem IsGround.logical {v : (ℰ → G) → ℂ} (h : IsGround v) :
    IsLogical (fun i : G × G ↦ v (windingConfig i.1 i.2)) := by
  refine ⟨fun i hi ↦ ?_, fun k i ↦ ?_⟩
  · simpa only [winding_windingConfig] using commute_winding (h.flat _ hi)
  · rw [← gaugeAct_const_windingConfig, h.gauge]

variable (L) in
theorem IsLogical.exists_ground {f : G × G → ℂ} (hf : IsLogical f) :
    ∃ u : (ℰ → G) → ℂ, IsGround u ∧ ∀ i : G × G, u (windingConfig i.1 i.2) = f i := by
  classical
  refine ⟨fun x ↦ if IsFlat (squareTorusPlaquettes L) x then f (winding x) else 0,
    ⟨fun x hx ↦ ?_, fun k x ↦ ?_⟩, fun i ↦ ?_⟩
  · exact Classical.byContradiction fun h ↦ hx (ite_eq_right h)
  · rw [isFlat_gaugeAct_iff, winding_gaugeAct, hf.conjugate]
  simp only [winding_windingConfig, Prod.mk.eta]
  by_cases h : f i = 0
  · simp [h]
  exact ite_eq_left (isFlat_windingConfig (hf.support _ h))

end LGT.QuantumDouble.TreeRegisters

end

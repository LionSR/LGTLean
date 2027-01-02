/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Readout
import LGTLean.Models.PureGauge.Double.LogicalPair
import LGTLean.Net.UniformMarginal.BellForm

/-!
# Exact Bell form of every ground wave

Read only surviving links. In the resulting basis, the erased registers
are paired with an equal number of surviving registers. The two
unpaired registers hold exactly the logical amplitudes.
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

/-- All sector amplitudes share the same basis change. -/
theorem form (hu : IsGround u) : BellCut.Form (cutEquiv 𝕏 D) r.readout u
    (fun i : G × G ↦ u (windingConfig i.1 i.2)) := by
  intro a b i
  split_ifs with h
  · subst b
    rw [r.diagonal]
    unfold sew
    exact hu.gauge _ _
  by_contra hn
  exact h ((r.diagonal_iff a b i).1 (fun v _ ↦ hu.flat _ hn v))

/-- This describes the whole code, in both directions and at any scale. -/
theorem ground_iff :
    IsGround u ↔ ∃ f : G × G → ℂ, IsLogical f ∧ BellCut.Form (cutEquiv 𝕏 D) r.readout u f := by
  constructor
  · exact fun hu ↦ ⟨_, hu.logical, r.form hu⟩
  rintro ⟨f, hf, hu⟩
  obtain ⟨w, hw, he⟩ := hf.exists_ground L
  have hx := r.form hw
  rw [show (fun i : G × G ↦ w (windingConfig i.1 i.2)) = f from funext he] at hx
  exact hu.unique hx ▸ hw

end LGT.QuantumDouble.Reader

end

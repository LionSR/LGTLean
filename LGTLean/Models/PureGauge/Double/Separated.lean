/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Signals
import LGTLean.Models.PureGauge.Double.Coordinates
import LGTLean.Net.Crossing.OrbitFidelity

/-!
# A lower bound on entanglement across any bipartition

Each eight separated corner comparisons cost at least one power
of the group order in squared product overlap. The bound depends
on the cut and holds throughout the quantum-double ground space.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquareTorus
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

variable {x y : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}
  {S : Finset ((ZMod L × ZMod L) × Bool)}

/-- Change every link by a specified vertex gauge. -/
def transform (k : 𝒱 → G) : Equiv.Perm (ℰ → G) where
  toFun := gaugeAct (Λ := squareTorus L) k
  invFun := gaugeAct (Λ := squareTorus L) k⁻¹
  left_inv z := by rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  right_inv z := by rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]

theorem separated_overlap (hL : 1 < L)
    (hS : ∀ i ∈ S, ¬ ((cornerPair i).1 ∈ D ↔ (cornerPair i).2 ∈ D))
    (hx : x ∈ 𝓦) (hn : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (f : RegionConfig 𝕏 D → ℂ) (g : ComplConfig 𝕏 D → ℂ)
    (hf : ∀ t, y t = f (cutEquiv 𝕏 D t).1 * g (cutEquiv 𝕏 D t).2) :
    ∃ m : ℕ, S.card ≤ 8 * m ∧ (Fintype.card G : ℝ) ^ m * ‖⟪y, x⟫_ℂ‖ ^ 2 ≤ 1 := by
  let : Fact (1 < L) := ⟨hL⟩
  obtain ⟨T, ht, hp⟩ := exists_signals G bend hS
  have hu := mem_doubleCode.1 hx
  have hb := Crossing.orbit_fidelity (cutEquiv 𝕏 D)
    (fun t : T → G ↦ transform (signal T t)) (IsFlat (squareTorusPlaquettes L))
    hn hy hu.flat (fun t ↦ hu.gauge _) hp f g hf
  rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at hb
  exact ⟨_, by simpa only [Fintype.card_bool] using ht, hb⟩

end LGT.QuantumDouble

end

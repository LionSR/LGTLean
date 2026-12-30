/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.PairEncoder
import LGTLean.Net.Routing.OneSymbol

/-!
# Physical pair-gate budgets

One symbol per site is sufficient. The entire preparation may be
done with diameter two gates, with no postselection.
-/

open Finset LGT.GroupElement LGT.QuantumDouble.TreeRegisters ManyBody.Routing ManyBody.Crossing
open Matrix QuantumCircuit ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

variable [Fintype G] [DecidableEq G]
  {W : Submodule ℂ (EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G))}
  {b w k : ℕ} {F : ℝ} {post : Bool}

open LGT.QuantumDouble.TreeRegisters.Dyadic

theorem physical_encoder {v : 𝓚} (h : v ∈ 𝓦) :
    ∃ c : UnitaryCircuit (couplings (near (L := L) 2)) 𝕏, c.depth ≤ 3 * L + 2 ∧
      c.gateCount ≤ 3 * L ^ 2 + 2 * L ∧
      ∃ p : ℰ → G → ℂ, v.ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i) := by
  rw [← pairDepth_local, ← pairWork_local]
  exact pair_prepare (hasCouplings _) le_rfl (by decide) h

/-- The same resource limit in the adaptive accounting model,
including the smallest possible wire dimension. -/
theorem physical_preparable (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hb : 0 < b) (hF : F ≤ 1) :
    CanReach W b F post (3 * L ^ 2 + 2 * L) := by
  obtain ⟨x, hx, hn⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  have hv := W.smul_mem (‖x‖ : ℂ)⁻¹ hx
  obtain ⟨c, _, hc, p, hp⟩ := pair_prepare (k := 0)
    (hasPairs _) (t := 2) le_rfl (by decide) (hW hv)
  rw [← pairWork_local]
  exact .of_unitary hb hF hc hv (by simp [norm_smul, hn]) hp

omit [NeZero L] in
theorem physical_budget (hb : b < 5) (hL : 80 * b ≤ L) :
    b ^ 2 * (3 * L ^ 2 + 2 * L + 1 - 2 * L ^ 2) ≤ 41 * (2 * L ^ 2) := by
  by_cases hz : b = 0
  · simp [hz]
  have ht := Nat.pow_le_pow_left (show b ≤ 4 by omega) 2
  have hl : L ≤ L ^ 2 := Nat.le_self_pow (by decide) _
  refine (Nat.mul_le_mul_right _ ht).trans ?_
  omega

end LGT.QuantumDouble

end

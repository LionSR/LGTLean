/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.PreparationCost

/-!
# Minimum work for any nonempty target inside the code

The same theorems hold for deterministic preparation and for the
more permissive model that charges only the selected paths.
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

/-- **The exact optimum with linear memory.** Both inequalities
include all two-site operations, even ones of arbitrary diameter.
The target can be a single line or the entire ground space. -/
theorem optimum_linear (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hL : 1 < L)
    (hb : 2 * L ≤ b) (hf : (Fintype.card G : ℝ)⁻¹ < F) (hF : F ≤ 1) :
    IsLeast {w | CanReach W b F post w} (2 * L ^ 2 - 1) :=
  ⟨row_preparable hW hne hb hF, fun _ hw ↦ reach_lower hW hL hf hw⟩

/-- Small memories must pay extra. The upper inequality is attained
as a budget by exact deterministic preparation, independently of
the requested fidelity and the postselection allowance. -/
theorem optimum_sandwich (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hr : 0 < r)
    (hb : sweepWidth r ≤ b) (hL : 80 * b ≤ L)
    (hf : ((Fintype.card G : ℝ) ^ (k + 1))⁻¹ < F) (hF : F ≤ 1) (post : Bool) :
    ∃ w, IsLeast {w | CanReach W b F post w} w ∧
      memoryThreshold L 2 b ≤ w + 1 + 6 * k ∧ w ≤ sweepWork L r := by
  classical
  have he : ∃ w, CanReach W b F post w := ⟨_, sweep_preparable hW hne hr hb hF⟩
  have hp : 0 < b := lt_of_lt_of_le (by unfold sweepWidth LGT.SquareTorus.Tile.capacity; omega) hb
  have hh := Nat.find_spec he
  exact ⟨_, ⟨hh, fun _ h ↦ Nat.find_min' he h⟩, reach_excess hW hp hL hf hh,
    Nat.find_min' he (sweep_preparable hW hne hr hb hF)⟩

/-- At the connectivity budget, linear memory is also necessary. -/
theorem necessary_linear (hW : W ≤ 𝓦) (hb : 0 < b)
    (hf : (Fintype.card G : ℝ)⁻¹ < F)
    (h : CanReach W b F post (2 * L ^ 2 - 1)) : L < 80 * b := by
  by_contra! hs
  have hi : ((Fintype.card G : ℝ) ^ (0 + 1))⁻¹ < F := by simpa using hf
  have hh := (memoryThreshold_le (by decide) hb).1 (reach_excess hW hb hs hi h)
  have hl : 0 < L := NeZero.pos _
  have ht : 0 < 2 * L ^ 2 := by positivity
  rw [Nat.sub_add_cancel ht, Nat.add_mul, Nat.one_mul] at hh
  omega

end LGT.QuantumDouble

end

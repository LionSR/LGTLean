/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WorkOptimum
import LGTLean.Models.PureGauge.Double.Physical

/-!
# Two-sided inverse-square memory law

Let `N = 2 L²` and let `w` be the minimum number of pair interactions.
The excess `w + 1 - N` is between `N / (400 b²)` and `41 N / b²`,
with no logarithmic losses. All constants are absolute.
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

omit [NeZero L] in
private theorem width_budget (hb : 5 ≤ b) : sweepWidth ((b + 2) / 6) ≤ b := by
  unfold sweepWidth LGT.SquareTorus.Tile.capacity
  omega

omit [NeZero L] in
theorem sweep_budget (hb : 5 ≤ b) (hL : 80 * b ≤ L) :
    b ^ 2 * (sweepWork L ((b + 2) / 6) + 1 - 2 * L ^ 2) ≤ 41 * (2 * L ^ 2) := by
  let r := (b + 2) / 6
  let K := (L - 1) / r + 1
  have he : b ≤ 9 * r := by unfold r; omega
  have ht : b * K ≤ 9 * L + b := by
    have hh : r * ((L - 1) / r) ≤ L := (Nat.mul_div_le _ _).trans (Nat.sub_le ..)
    unfold K
    rw [mul_add, mul_one]
    apply Nat.add_le_add_right
    exact (Nat.mul_le_mul_right _ he).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hh)
  have h1 := Nat.pow_le_pow_left (show 80 * (b * K) ≤ 721 * L by omega) 2
  have h2 := Nat.pow_le_pow_left hL 2
  have hh : sweepWork L ((b + 2) / 6) + 1 - 2 * L ^ 2 = K ^ 2 + 1 := by
    change 2 * L ^ 2 + K ^ 2 + 1 - 2 * L ^ 2 = _
    omega
  rw [hh, mul_add, mul_one, ← mul_pow]
  rw [mul_pow 80, mul_pow 721] at h1
  rw [mul_pow] at h2
  omega

/-- Upper bound at all memory sizes, including a single symbol.
Only the intermediate capacities require the blocked construction. -/
def workUpper (L b : ℕ) :=
  if 2 * L ≤ b then 2 * L ^ 2 - 1
  else if b < 5 then 3 * L ^ 2 + 2 * L
  else sweepWork L ((b + 2) / 6)

theorem upper_preparable (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hb : 0 < b) (hF : F ≤ 1) :
    CanReach W b F post (workUpper L b) := by
  rw [workUpper]
  split
  · exact row_preparable hW hne ‹_› hF
  split
  · exact physical_preparable hW hne hb hF
  exact sweep_preparable hW hne (by omega) (width_budget (by omega)) hF

omit [NeZero L] in
theorem workUpper_budget (hb : 0 < b) (hL : 80 * b ≤ L) :
    b ^ 2 * (workUpper L b + 1 - 2 * L ^ 2) ≤ 41 * (2 * L ^ 2) := by
  rw [workUpper, ite_eq_right (by omega)]
  split
  · exact physical_budget ‹_› hL
  exact sweep_budget (by omega) hL

/-- The least work exists for all positive memories. -/
theorem optimum_exists (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hb : 0 < b) (hF : F ≤ 1) (post : Bool) :
    ∃ w, IsLeast {w | CanReach W b F post w} w ∧ w ≤ workUpper L b := by
  classical
  have hp := upper_preparable (post := post) hW hne hb hF
  have he : ∃ w, CanReach W b F post w := ⟨_, hp⟩
  exact ⟨_, ⟨Nat.find_spec he, fun _ h ↦ Nat.find_min' he h⟩, Nat.find_min' he hp⟩

/-- **The inverse-square law at the true optimum.** Either outcome
model, any nonzero target subspace, any fidelity above inverse group
order. The displayed inequalities are over naturals. -/
theorem optimum_inverse_square (hW : W ≤ 𝓦) (hne : W ≠ ⊥)
    (hb : 0 < b) (hL : 80 * b ≤ L)
    (hf : (Fintype.card G : ℝ)⁻¹ < F) (hF : F ≤ 1) (post : Bool) :
    ∃ w, IsLeast {w | CanReach W b F post w} w ∧
      2 * L ^ 2 ≤ 400 * b ^ 2 * (w + 1 - 2 * L ^ 2) ∧
      b ^ 2 * (w + 1 - 2 * L ^ 2) ≤ 41 * (2 * L ^ 2) := by
  have hi : ((Fintype.card G : ℝ) ^ (0 + 1))⁻¹ < F := by simpa using hf
  obtain ⟨w, hmin, hup⟩ := optimum_exists hW hne hb hF post
  have hlo := reach_excess hW hb hL hi hmin.1
  have hw := (memoryThreshold_le (by decide) (by omega : 0 < b)).1 hlo
  simp only [Nat.mul_zero, Nat.add_zero] at hw
  have ht := reach_lower hW (by omega) hf hmin.1
  refine ⟨w, hmin, ?_, (Nat.mul_le_mul_left _
    (Nat.sub_le_sub_right (Nat.add_le_add_right hup 1) _)).trans (workUpper_budget hb hL)⟩
  rw [blockCost, show 200 * 2 = 400 by decide, add_mul, one_mul] at hw
  rw [Nat.mul_sub]
  omega

end LGT.QuantumDouble

end

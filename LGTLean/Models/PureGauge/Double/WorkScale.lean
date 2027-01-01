/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WorkBounds

/-!
# The entire memory range, including saturation

The work above the connectivity minimum, rounded up to one gate,
is uniformly comparable to the number of links divided by the
square of memory, capped at the linear-memory threshold. Above that
threshold we know the exact optimum.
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
private theorem tile_budget (hb : 5 ≤ b) (h : b < 2 * L) :
    b ^ 2 * (sweepWork L ((b + 2) / 6) + 1 - 2 * L ^ 2) ≤ 125 * L ^ 2 := by
  let r := (b + 2) / 6
  let K := (L - 1) / r + 1
  have he : b ≤ 9 * r := by unfold r; omega
  have hs : b * ((L - 1) / r) ≤ 9 * L := by
    refine (Nat.mul_le_mul_right _ he).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_div_le _ _).trans (Nat.sub_le ..))
  have h1 := Nat.pow_le_pow_left (show b * K ≤ 11 * L by unfold K; rw [mul_add]; omega) 2
  have h2 := Nat.pow_le_pow_left h.le 2
  change b ^ 2 * (2 * L ^ 2 + K ^ 2 + 1 - 2 * L ^ 2) ≤ _
  rw [add_assoc, Nat.add_sub_cancel_left, mul_add, mul_one, ← mul_pow]
  rw [mul_pow 11] at h1
  rw [mul_pow] at h2
  omega

theorem workUpper_uniform (b : ℕ) :
    b ^ 2 * (workUpper L b + 1 - 2 * L ^ 2) ≤ 125 * L ^ 2 := by
  have hp : 0 < L := NeZero.pos _
  rw [workUpper]
  split
  · have : 0 < 2 * L ^ 2 := by positivity
    rw [Nat.sub_add_cancel this, Nat.sub_self, mul_zero]
    exact Nat.zero_le _
  split
  · have ht := Nat.pow_le_pow_left (show b ≤ 4 by omega) 2
    have hl : L ≤ L ^ 2 := Nat.le_self_pow (by decide) _
    refine (Nat.mul_le_mul_right _ ht).trans ?_
    omega
  exact tile_budget (by omega) (by omega)

/-- **All aspect ratios.** Write `N = 2L²` and `B = min(b,2L)`.
Rounding excess work up to one gate gives a uniform two-sided
`Θ(N/B²)` law. For `b ≥ 2L` the excess is exactly zero. -/
theorem optimum_scale (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hb : 0 < b) (hL : 1 < L)
    (hf : (Fintype.card G : ℝ)⁻¹ < F) (hF : F ≤ 1) (post : Bool) :
    ∃ w, IsLeast {w | CanReach W b F post w} w ∧ 2 * L ^ 2 - 1 ≤ w ∧
      (2 * L ≤ b → w = 2 * L ^ 2 - 1) ∧
      2 * L ^ 2 ≤ 12800 * min b (2 * L) ^ 2 * max 1 (w + 1 - 2 * L ^ 2) ∧
      min b (2 * L) ^ 2 * max 1 (w + 1 - 2 * L ^ 2) ≤ 125 * L ^ 2 := by
  obtain ⟨w, hmin, hu⟩ := optimum_exists hW hne hb hF post
  have hw := reach_lower hW hL hf hmin.1
  refine ⟨w, hmin, hw, fun h ↦ hmin.unique (optimum_linear hW hne hL h hf hF), ?_, ?_⟩
  · by_cases hs : 80 * b ≤ L
    · obtain ⟨u, hm, hl, _⟩ := optimum_inverse_square hW hne hb hs hf hF post
      rw [hmin.unique hm, min_eq_left (by omega)]
      exact hl.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (le_max_right ..))
    have hh := Nat.pow_le_pow_left (show L ≤ 80 * min b (2 * L) by omega) 2
    rw [mul_pow] at hh
    refine le_trans ?_ (Nat.mul_le_mul_left _ (le_max_left 1 _))
    omega
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
  refine max_le ?_ ((Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left _ _) _)
    (Nat.sub_le_sub_right (Nat.add_le_add_right hu 1) _)).trans (workUpper_uniform b))
  have hh := Nat.pow_le_pow_left (min_le_right b (2 * L)) 2
  rw [mul_pow] at hh
  omega

end LGT.QuantumDouble

end

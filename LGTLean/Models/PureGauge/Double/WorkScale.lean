/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WorkBounds

/-!
# The least work for all sizes of the registers

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

`CanReach W b F post w` (`ManyBody.Routing.CanReach`) says that an adaptive circuit of two-site
gates at arbitrary distance, with one site per link and intermediate registers of dimension at most
`|G| ^ b`, turns a mixture of product states into a state of weight at least `F` in `W`, and that
its work, the number of gates on two different sites, is at most `w`. For `post = true` one may
condition on outcomes of positive total probability.

Let `L > 1`, let `W ≠ 0` be a subspace of the ground space, `b ≥ 1` and `1 / |G| < F ≤ 1`, and let
`w` be the least work with which the weight `F` in `W` is reached. Put `B = min b (2 L)` and
`e = max 1 (w + 1 - 2 L²)`, with the difference of natural numbers. Then `w ≥ 2 L² - 1`, with
equality for `b ≥ 2 L`, and

    2 L² / (12800 B ^ 2) ≤ e ≤ 125 L² / B ^ 2.

So the excess of the work over `2 L² - 1`, which is the number of gates needed to connect all links,
is of the order `L² / b²` until it saturates at `b` of the order `L`. The constants do not depend on
`L`, `b`, `G`, `W` or `F`.

## Main results

* `LGT.QuantumDouble.workUpper_uniform`: the upper bound for the explicit circuits.
* `LGT.QuantumDouble.optimum_scale`: the two bounds.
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

/-- For every `b` the number `w = workUpper L b` satisfies `b ^ 2 (w + 1 - 2 L²) ≤ 125 L²`. -/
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

/-- **The least work for all sizes of the registers.** Let `L > 1`, `b ≥ 1` and
`1 / |G| < F ≤ 1`, and let `W ≠ 0` be a subspace of the ground space. The least work `w`
with which the weight `F` in `W` is reached satisfies `w ≥ 2 L² - 1`, with equality if
`b ≥ 2 L`. With `B = min b (2 L)` and `e = max 1 (w + 1 - 2 L²)`, moreover,
`2 L² ≤ 12800 B ^ 2 e` and `B ^ 2 e ≤ 125 L²`. -/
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

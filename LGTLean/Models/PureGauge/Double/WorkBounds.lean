/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WorkOptimum
import LGTLean.Models.PureGauge.Double.Physical

/-!
# The excess of the work over `2 L²` is of the order `L² / b²`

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

Let `W ≠ 0` be a subspace of the ground space, `b ≥ 1`, `L ≥ 80 b` and `1 / |G| < F ≤ 1`, and let
`w` be the least work with which the weight `F` in `W` is reached. With the number `N = 2 L²` of
links

    N / (400 b ^ 2) ≤ w + 1 - N ≤ 41 N / b ^ 2.

The constants do not depend on `L`, `b`, `G`, `W` or `F`, and the bounds hold with and without
conditioning on outcomes. The upper bound uses three circuits, depending on the size of the
registers (`workUpper`).

## Main definitions

* `LGT.QuantumDouble.workUpper`: an upper bound on the least work for every `b ≥ 1`.

## Main results

* `LGT.QuantumDouble.optimum_exists`: the least work exists and is at most `workUpper L b`.
* `LGT.QuantumDouble.optimum_inverse_square`: the displayed inequalities.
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
/-- For `b ≥ 5`, `80 b ≤ L` and `r = ⌊(b + 2) / 6⌋` the number `w = sweepWork L r` satisfies
`b ^ 2 (w + 1 - 2 L²) ≤ 41 * 2 L²`. -/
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

/-- The work of an explicit circuit with registers for `b ≥ 1` group elements: `2 L² - 1` for
`b ≥ 2 L`, `3 L² + 2 L` for `b < 5`, and `sweepWork L r` with `r = ⌊(b + 2) / 6⌋` in all
other cases. -/
def workUpper (L b : ℕ) :=
  if 2 * L ≤ b then 2 * L ^ 2 - 1
  else if b < 5 then 3 * L ^ 2 + 2 * L
  else sweepWork L ((b + 2) / 6)

/-- Let `W ≠ 0` be a subspace of the ground space, `b ≥ 1` and `F ≤ 1`. Then the weight `F` in
`W` is reached with work `workUpper L b`. -/
theorem upper_preparable (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hb : 0 < b) (hF : F ≤ 1) :
    CanReach W b F post (workUpper L b) := by
  rw [workUpper]
  split
  · exact row_preparable hW hne ‹_› hF
  split
  · exact physical_preparable hW hne hb hF
  exact sweep_preparable hW hne (by omega) (width_budget (by omega)) hF

omit [NeZero L] in
/-- For `b ≥ 1` and `80 b ≤ L` the number `w = workUpper L b` satisfies
`b ^ 2 (w + 1 - 2 L²) ≤ 41 * 2 L²`. -/
theorem workUpper_budget (hb : 0 < b) (hL : 80 * b ≤ L) :
    b ^ 2 * (workUpper L b + 1 - 2 * L ^ 2) ≤ 41 * (2 * L ^ 2) := by
  rw [workUpper, ite_eq_right (by omega)]
  split
  · exact physical_budget ‹_› hL
  exact sweep_budget (by omega) hL

/-- Let `W ≠ 0` be a subspace of the ground space, `b ≥ 1` and `F ≤ 1`. The least work with
which the weight `F` in `W` is reached exists and is at most `workUpper L b`. -/
theorem optimum_exists (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hb : 0 < b) (hF : F ≤ 1) (post : Bool) :
    ∃ w, IsLeast {w | CanReach W b F post w} w ∧ w ≤ workUpper L b := by
  classical
  have hp := upper_preparable (post := post) hW hne hb hF
  have he : ∃ w, CanReach W b F post w := ⟨_, hp⟩
  exact ⟨_, ⟨Nat.find_spec he, fun _ h ↦ Nat.find_min' he h⟩, Nat.find_min' he hp⟩

/-- **The least work for bounded registers.** Let `W ≠ 0` be a subspace of the ground space,
`b ≥ 1`, `80 b ≤ L` and `1 / |G| < F ≤ 1`. The least work `w` with which the weight `F` in
`W` is reached satisfies `2 L² ≤ 400 b ^ 2 (w + 1 - 2 L²)` and
`b ^ 2 (w + 1 - 2 L²) ≤ 41 * 2 L²`. The differences are those of natural numbers. -/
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

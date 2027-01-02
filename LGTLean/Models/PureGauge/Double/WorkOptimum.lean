/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.PreparationCost

/-!
# The least number of two-site gates for the preparation of ground states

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

Let `W ≠ 0` be a subspace of the ground space, and let `w` be the least work for which
`CanReach W b F post w` holds.

* If `L > 1`, `b ≥ 2 L` and `1 / |G| < F ≤ 1`, then `w = 2 L² - 1`.
* If `b ≥ max 5 (6 r - 2)` with `r ≥ 1`, `L ≥ 80 b` and `|G| ^ (-(k + 1)) < F ≤ 1`, then
  `2 L² + ⌈2 L² / (400 b ^ 2)⌉ ≤ w + 1 + 6 k` and `w ≤ 2 L² + ((L - 1) / r + 1) ^ 2`.

Conversely, if some `F > 1 / |G|` is reached with work `2 L² - 1`, then `b > L / 80`. So a memory
proportional to `L` is necessary for the absolute minimum of the work. The results are the same with
and without conditioning on outcomes.

## Main results

* `LGT.QuantumDouble.optimum_linear`, `LGT.QuantumDouble.optimum_sandwich`,
  `LGT.QuantumDouble.necessary_linear`.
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

/-- **The exact minimum for large registers.** Let `L > 1`, `b ≥ 2 L` and `1 / |G| < F ≤ 1`, and let
`W ≠ 0` be a subspace of the ground space. The least work with which the weight `F` in `W` is
reached is `2 L² - 1`. -/
theorem optimum_linear (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hL : 1 < L)
    (hb : 2 * L ≤ b) (hf : (Fintype.card G : ℝ)⁻¹ < F) (hF : F ≤ 1) :
    IsLeast {w | CanReach W b F post w} (2 * L ^ 2 - 1) :=
  ⟨row_preparable hW hne hb hF, fun _ hw ↦ reach_lower hW hL hf hw⟩

/-- Let `W ≠ 0` be a subspace of the ground space, `r ≥ 1`, `b ≥ max 5 (6 r - 2)`, `L ≥ 80 b` and
`|G| ^ (-(k + 1)) < F ≤ 1`. The least work `w` with which the weight `F` in `W` is reached exists,
and `memoryThreshold L 2 b ≤ w + 1 + 6 k` and `w ≤ sweepWork L r`. -/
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

/-- Let `b ≥ 1`. If a weight `F > 1 / |G|` in a subspace of the ground space is reached with work
`2 L² - 1` and registers of dimension at most `|G| ^ b`, then `L < 80 b`. -/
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

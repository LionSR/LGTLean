/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.RowEncoder
import LGTLean.Models.PureGauge.Double.WireSelection
import LGTLean.Net.Routing.Preparation

/-!
# The number of two-site gates needed to prepare ground states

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

Let `W` be a subspace of the ground space. The following bounds on the work `w` are collected from
the other files.

* If `W ≠ 0` and `F ≤ 1`, then `F` is reached with `w = 2 L² - 1` for `b ≥ 2 L`, and with
  `w = 2 L² + ((L - 1) / r + 1) ^ 2` for `b ≥ max 5 (6 r - 2)`, `r ≥ 1`.
* If `F > 1 / |G|` is reached and `L > 1`, then `w ≥ 2 L² - 1`.
* If `F > |G| ^ (-(k + 1))` is reached, `b ≥ 1` and `L ≥ 80 b`, then
  `w + 1 + 6 k ≥ 2 L² + ⌈2 L² / (400 b ^ 2)⌉`.

The upper bounds come from unitary circuits, and the lower bounds hold also with conditioning on
outcomes.

## Main results

* `LGT.QuantumDouble.sweep_preparable`, `LGT.QuantumDouble.row_preparable`: the upper bounds.
* `LGT.QuantumDouble.reach_join`, `LGT.QuantumDouble.reach_memory`: bounds on the weight for given
  work.
* `LGT.QuantumDouble.reach_lower`, `LGT.QuantumDouble.reach_excess`: the lower bounds on the work.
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

omit [Group G] [DecidableEq G] in
private theorem unit_vector (h : W ≠ ⊥) : ∃ v ∈ W, ‖v‖ = 1 := by
  obtain ⟨x, hx, hn⟩ := W.exists_mem_ne_zero_of_ne_bot h
  exact ⟨_, W.smul_mem (‖x‖ : ℂ)⁻¹ hx, by simp [norm_smul, hn]⟩

/-- Let `W ≠ 0` be a subspace of the ground space, `r ≥ 1`, `b ≥ max 5 (6 r - 2)` and `F ≤ 1`.
Then the weight `F` in `W` is reached with work
`sweepWork L r = 2 L² + ((L - 1) / r + 1) ^ 2`. -/
theorem sweep_preparable (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hr : 0 < r)
    (hb : sweepWidth r ≤ b) (hF : F ≤ 1) :
    CanReach W b F post (sweepWork L r) := by
  obtain ⟨v, hv, hn⟩ := unit_vector hne
  obtain ⟨c, hc⟩ := exists_memory_encoder L G hr
  obtain ⟨f, _, he⟩ := (hc.ground v).1 (hW hv)
  refine .of_clean (by unfold sweepWidth LGT.SquareTorus.Tile.capacity; omega)
    hb hF hc.1 ?_ hv hn he
  exact product_mixture _ _ _ _

/-- Let `W ≠ 0` be a subspace of the ground space, `b ≥ 2 L` and `F ≤ 1`. Then the weight `F` in
`W` is reached with work `2 L² - 1`. -/
theorem row_preparable (hW : W ≤ 𝓦) (hne : W ≠ ⊥)
    (hb : 2 * L ≤ b) (hF : F ≤ 1) :
    CanReach W b F post (2 * L ^ 2 - 1) := by
  obtain ⟨v, hv, hn⟩ := unit_vector hne
  obtain ⟨c, hc, he⟩ := exists_row_encoder L G
  refine .of_clean (by have := NeZero.pos L; omega) hb hF hc ?_ hv hn (he v (hW hv))
  exact product_mixture _ _ _ _

/-- Let `L > 1`. A weight `F` reached with work `w` in a subspace of the ground space is at most
`|G| ^ (-joinExponent L w)`. -/
theorem reach_join (hW : W ≤ 𝓦) (hL : 1 < L)
    (h : CanReach W b F post w) :
    F ≤ ((Fintype.card G : ℝ) ^ joinExponent L w)⁻¹ := by
  refine h.fidelity (by positivity) ?_
  intro X _ _ c z _ hw α f u he hu v hv hn
  exact join_weight hL KrausGate.ev c z hw α f he hu (hW hv) hn

/-- Let `b ≥ 1` and `80 b ≤ L`. A weight `F` reached with work `w` and registers of dimension at
most `|G| ^ b` in a subspace of the ground space is at most
`|G| ^ (-memoryExponent L 2 b w)`. -/
theorem reach_memory (hW : W ≤ 𝓦) (hb : 0 < b) (hL : 80 * b ≤ L)
    (h : CanReach W b F post w) :
    F ≤ ((Fintype.card G : ℝ) ^ memoryExponent L 2 b w)⁻¹ := by
  refine h.fidelity (by positivity) ?_
  intro X _ _ c z hz hw α f u he hu v hv hn
  exact memory_weight (by decide) hb hL KrausGate.ev c z hz hw α f he hu (hW hv) hn

/-- Let `L > 1`. If a weight `F > 1 / |G|` in a subspace of the ground space is reached with
work `w`, then `w ≥ 2 L² - 1`. -/
theorem reach_lower (hW : W ≤ 𝓦) (hL : 1 < L) (hF : (Fintype.card G : ℝ)⁻¹ < F)
    (h : CanReach W b F post w) : 2 * L ^ 2 - 1 ≤ w := by
  by_contra! he
  have hj : 1 ≤ joinExponent L w := by unfold joinExponent; omega
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  refine hF.not_ge ((reach_join hW hL h).trans (inv_anti₀ (by positivity) ?_))
  simpa only [pow_one] using pow_le_pow_right₀ hq hj

/-- Let `b ≥ 1` and `80 b ≤ L`. If a weight `F > |G| ^ (-(k + 1))` in a subspace of the ground
space is reached with work `w` and registers of dimension at most `|G| ^ b`, then
`memoryThreshold L 2 b ≤ w + 1 + 6 k`. -/
theorem reach_excess (hW : W ≤ 𝓦) (hb : 0 < b) (hL : 80 * b ≤ L)
    (hF : ((Fintype.card G : ℝ) ^ (k + 1))⁻¹ < F)
    (h : CanReach W b F post w) : memoryThreshold L 2 b ≤ w + 1 + 6 * k := by
  rw [← memoryExponent_le]
  by_contra! he
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  exact hF.not_ge ((reach_memory hW hb hL h).trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hq he)))

end LGT.QuantumDouble

end

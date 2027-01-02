/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.RowEncoder
import LGTLean.Models.PureGauge.Double.WireSelection
import LGTLean.Net.Routing.Preparation

/-!
# Two-site preparation of any subspace of the quantum double code

Every upper bound prepares a pure state deterministically. Every
lower bound allows an arbitrary separable mixture, outcome-dependent
later gates and, when requested, postselection.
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

theorem sweep_preparable (hW : W ≤ 𝓦) (hne : W ≠ ⊥) (hr : 0 < r)
    (hb : sweepWidth r ≤ b) (hF : F ≤ 1) :
    CanReach W b F post (sweepWork L r) := by
  obtain ⟨v, hv, hn⟩ := unit_vector hne
  obtain ⟨c, hc⟩ := exists_memory_encoder L G hr
  obtain ⟨f, _, he⟩ := (hc.ground v).1 (hW hv)
  refine .of_clean (by unfold sweepWidth LGT.SquareTorus.Tile.capacity; omega)
    hb hF hc.1 ?_ hv hn he
  exact product_mixture _ _ _ _

theorem row_preparable (hW : W ≤ 𝓦) (hne : W ≠ ⊥)
    (hb : 2 * L ≤ b) (hF : F ≤ 1) :
    CanReach W b F post (2 * L ^ 2 - 1) := by
  obtain ⟨v, hv, hn⟩ := unit_vector hne
  obtain ⟨c, hc, he⟩ := exists_row_encoder L G
  refine .of_clean (by have := NeZero.pos L; omega) hb hF hc ?_ hv hn (he v (hW hv))
  exact product_mixture _ _ _ _

theorem reach_join (hW : W ≤ 𝓦) (hL : 1 < L)
    (h : CanReach W b F post w) :
    F ≤ ((Fintype.card G : ℝ) ^ joinExponent L w)⁻¹ := by
  refine h.fidelity (by positivity) ?_
  intro X _ _ c z _ hw α f u he hu v hv hn
  exact join_weight hL KrausGate.ev c z hw α f he hu (hW hv) hn

theorem reach_memory (hW : W ≤ 𝓦) (hb : 0 < b) (hL : 80 * b ≤ L)
    (h : CanReach W b F post w) :
    F ≤ ((Fintype.card G : ℝ) ^ memoryExponent L 2 b w)⁻¹ := by
  refine h.fidelity (by positivity) ?_
  intro X _ _ c z hz hw α f u he hu v hv hn
  exact memory_weight (by decide) hb hL KrausGate.ev c z hz hw α f he hu (hW hv) hn

/-- Above inverse group order every preparation needs at least one
join per nonpivot site. -/
theorem reach_lower (hW : W ≤ 𝓦) (hL : 1 < L) (hF : (Fintype.card G : ℝ)⁻¹ < F)
    (h : CanReach W b F post w) : 2 * L ^ 2 - 1 ≤ w := by
  by_contra! he
  have hj : 1 ≤ joinExponent L w := by unfold joinExponent; omega
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  refine hF.not_ge ((reach_join hW hL h).trans (inv_anti₀ (by positivity) ?_))
  simpa only [pow_one] using pow_le_pow_right₀ hq hj

/-- Even a postselected approximant at exponentially small fidelity
must pay the excess, with at most six units of credit per power of
the inverse group order in the tolerance. -/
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

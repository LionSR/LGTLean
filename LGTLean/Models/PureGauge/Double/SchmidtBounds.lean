/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.UniformCriterion
import LGTLean.Gauge.Lattices.TorusTrees
import LGTLean.Net.UniformMarginal.Optimum

/-!
# Exact Schmidt costs for every finite group

For a simultaneous torus tree the Schmidt rank is exponential in the
area of the lattice. At each smaller rank the best achievable squared
overlap is exactly the retained fraction of this rank.
-/

open Finset Matrix ManyBody LGT.GroupElement
open scoped InnerProductSpace

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ} [NeZero L] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

variable {x y : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}

theorem TwoForests.rank_bound (h : TwoForests D) (hx : x ∈ 𝓦) (hn : ‖x‖ = 1)
    (hy : ‖y‖ = 1) : (Fintype.card G : ℝ) ^ D.card * ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ cutRank D y.ofLp := by
  have hu : UniformMarginal 𝕏 D x.ofLp := h.transition hx hx
  have hh := hu.rank_bound hn hy
  rw [card_regionConfig (X := 𝕏), prod_const, Nat.cast_pow] at hh
  exact hh

theorem TwoForests.rank (h : TwoForests D) (hx : x ∈ 𝓦) (hn : ‖x‖ = 1) :
    cutRank D x.ofLp = Fintype.card G ^ D.card := by
  have hu : UniformMarginal 𝕏 D x.ofLp := h.transition hx hx
  rw [hu.rank hn, card_regionConfig (X := 𝕏), prod_const]

theorem TwoForests.best (h : TwoForests D) (hx : x ∈ 𝓦) (hn : ‖x‖ = 1)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ Fintype.card G ^ D.card) :
    IsGreatest {t : ℝ | ∃ y : 𝓚, ‖y‖ = 1 ∧ cutRank D y.ofLp ≤ k ∧ ‖⟪x, y⟫_ℂ‖ ^ 2 = t}
      ((k : ℝ) / (Fintype.card G : ℝ) ^ D.card) := by
  have hu : UniformMarginal 𝕏 D x.ofLp := h.transition hx hx
  have he : Fintype.card (RegionConfig 𝕏 D) = Fintype.card G ^ D.card := by
    rw [card_regionConfig (X := 𝕏), prod_const]
  have hh := hu.best hn h1 (he.symm ▸ hk)
  rw [he, Nat.cast_pow] at hh
  exact hh

/-- One cut simultaneously witnesses the sharp area exponent for
every ground vector and every choice of truncation rank. -/
theorem TreeCut.best (h : TreeCut D) (hx : x ∈ 𝓦) (hn : ‖x‖ = 1)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ Fintype.card G ^ (L ^ 2 - 1)) :
    IsGreatest {t : ℝ | ∃ y : 𝓚, ‖y‖ = 1 ∧ cutRank D y.ofLp ≤ k ∧ ‖⟪x, y⟫_ℂ‖ ^ 2 = t}
      ((k : ℝ) / (Fintype.card G : ℝ) ^ (L ^ 2 - 1)) := by
  rw [← h.size] at hk ⊢
  exact h.1.best hx hn h1 hk

end LGT.SquareTorus

end

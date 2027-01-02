/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.UniformCriterion
import LGTLean.Gauge.Lattices.TorusTrees
import LGTLean.Net.UniformMarginal.Optimum

/-!
# The Schmidt rank of the ground states across a tree

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let `D` be a set of links without a cycle in the torus and in its dual lattice (`TwoForests D`), and
`q = |G|`. Every normalized ground state has a maximally mixed reduced state on `D`. Hence its
Schmidt rank across `D` is `q ^ |D|`, and for `1 ≤ k ≤ q ^ |D|` the largest squared overlap with a
unit vector of Schmidt rank at most `k` is exactly

    k / q ^ |D| .

If `D` is a spanning tree of both lattices (`TreeCut D`), then `|D| = L² - 1`, and the rank grows
exponentially with the area of the torus.

## Main results

* `LGT.SquareTorus.TwoForests.rank`: the Schmidt rank.
* `LGT.SquareTorus.TwoForests.rank_bound`: the bound for every unit vector.
* `LGT.SquareTorus.TwoForests.best`, `LGT.SquareTorus.TreeCut.best`: the maximal overlap.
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

/-- Let `D` contain no cycle of the torus or of the dual lattice. For a normalized ground state
`x` and a unit vector `y`, `|G| ^ |D| * |⟨x, y⟩|²` is at most the Schmidt rank of `y` across
`D`. -/
theorem TwoForests.rank_bound (h : TwoForests D) (hx : x ∈ 𝓦) (hn : ‖x‖ = 1)
    (hy : ‖y‖ = 1) : (Fintype.card G : ℝ) ^ D.card * ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ cutRank D y.ofLp := by
  have hu : UniformMarginal 𝕏 D x.ofLp := h.transition hx hx
  have hh := hu.rank_bound hn hy
  rw [card_regionConfig (X := 𝕏), prod_const, Nat.cast_pow] at hh
  exact hh

/-- If `D` contains no cycle of the torus or of the dual lattice, then every normalized ground
state has the Schmidt rank `|G| ^ |D|` across `D`. -/
theorem TwoForests.rank (h : TwoForests D) (hx : x ∈ 𝓦) (hn : ‖x‖ = 1) :
    cutRank D x.ofLp = Fintype.card G ^ D.card := by
  have hu : UniformMarginal 𝕏 D x.ofLp := h.transition hx hx
  rw [hu.rank hn, card_regionConfig (X := 𝕏), prod_const]

/-- Let `D` contain no cycle of the torus or of the dual lattice, and let `1 ≤ k ≤ |G| ^ |D|`. The
largest squared overlap of a given normalized ground state with a unit vector of Schmidt rank at
most `k` across `D` is `k / |G| ^ |D|`. -/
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

/-- Let `D` be a spanning tree of the torus and of the dual lattice, and let
`1 ≤ k ≤ |G| ^ (L² - 1)`. The largest squared overlap of a given normalized ground state
with a unit vector of Schmidt rank at most `k` across `D` is `k / |G| ^ (L² - 1)`. -/
theorem TreeCut.best (h : TreeCut D) (hx : x ∈ 𝓦) (hn : ‖x‖ = 1)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ Fintype.card G ^ (L ^ 2 - 1)) :
    IsGreatest {t : ℝ | ∃ y : 𝓚, ‖y‖ = 1 ∧ cutRank D y.ofLp ≤ k ∧ ‖⟪x, y⟫_ℂ‖ ^ 2 = t}
      ((k : ℝ) / (Fintype.card G : ℝ) ^ (L ^ 2 - 1)) := by
  rw [← h.size] at hk ⊢
  exact h.1.best hx hn h1 hk

end LGT.SquareTorus

end

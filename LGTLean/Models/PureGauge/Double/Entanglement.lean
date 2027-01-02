/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.SchmidtBounds
import LGTLean.Models.PureGauge.Double.Normalization
import LGTLean.Net.UniformMarginal.Product

/-!
# The largest overlap of a ground state with a product state

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

For every finite group `G`, the largest value of `|⟨x, y⟩|²`, for a normalized ground state `x` and
a normalized product vector `y` of the `2 L²` links, is

    |G| ^ (-(L² - 1)).

The upper bound holds for every ground state: a product vector has Schmidt rank at most one across a
set of links which is a spanning tree of the torus and of its dual lattice, and such a set has
`L² - 1` links (`LGT.SquareTorus.TwoForests.rank_bound`). The value is attained by the basis vector
of the constant configuration `1`.

## Main results

* `LGT.QuantumDouble.product_bound`: the upper bound.
* `LGT.QuantumDouble.best_product`: the maximum.
-/

open Finset Matrix ManyBody LGT.GroupElement QuantumCircuit LGT.SquareTorus
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

variable {x y : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}

/-- The squared overlap of a normalized ground state with a normalized product vector is at most
`|G| ^ (-(L² - 1))`. -/
theorem product_bound (hx : x ∈ 𝓦) (hn : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (f : ℰ → G → ℂ) (hf : y.ofLp = productVector (X := 𝕏) f) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ ((Fintype.card G : ℝ) ^ (L ^ 2 - 1))⁻¹ := by
  have h := tree_weave (Equiv.refl (ZMod L)) 0 false
  have hh := h.1.rank_bound hx hn hy
  rw [h.size, hf] at hh
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
  exact hh.trans (by exact_mod_cast cutRank_productVector (X := 𝕏) f)

variable (L G) in
/-- The maximum of the squared overlap of a normalized ground state with a normalized product
vector is `|G| ^ (-(L² - 1))`. -/
theorem best_product :
    IsGreatest {t : ℝ | ∃ x ∈ 𝓦, ∃ y : 𝓚, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      (∃ f, y.ofLp = productVector (X := 𝕏) f) ∧ ‖⟪x, y⟫_ℂ‖ ^ 2 = t}
      (((Fintype.card G : ℝ) ^ (L ^ 2 - 1))⁻¹) := by
  constructor
  · obtain ⟨x, hx, hn, ho⟩ := central_attains (L := L) ((1, 1) : G × G)
      (fun _ ↦ ⟨Commute.one_right _, Commute.one_right _⟩)
    refine ⟨x, hx, _, hn, ?_, ?_, ho⟩
    · rw [PiLp.norm_single, norm_one]
    exact ⟨_, (productVector_single (X := 𝕏) (windingConfig 1 1)).symm⟩
  rintro _ ⟨_, hx, _, hn, hy, ⟨f, hf⟩, rfl⟩
  exact product_bound hx hn hy f hf

end LGT.QuantumDouble

end

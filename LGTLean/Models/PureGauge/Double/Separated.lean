/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Signals
import LGTLean.Models.PureGauge.Double.Coordinates
import LGTLean.Net.Crossing.OrbitFidelity

/-!
# The overlap of ground states with products across a cut

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let `D` be a set of links and `y` a unit vector that is a product of a function of the links in `D`
and a function of the other links. Let `S` be a set of pairs of links of the form
`LGT.SquareTorus.cornerPair i`, each consisting of two links that meet at a vertex, and suppose that
`D` contains exactly one link of each pair. For `L > 1` and every normalized ground state `x` there
is a number `m` with `|S| ≤ 8 m` and

    |G| ^ m * |⟨y, x⟩|² ≤ 1.

Proof. By `LGT.QuantumDouble.exists_signals` there are `|G| ^ m` gauge transformations such that at
most one of them, applied on `D` only, gives a flat configuration for fixed values outside `D`. The
state `x` is invariant under all of them and vanishes off the flat configurations, and
`ManyBody.Crossing.orbit_fidelity` gives the bound.

## Main definitions

* `LGT.QuantumDouble.transform`: a gauge transformation as a permutation of the configurations.

## Main results

* `LGT.QuantumDouble.separated_overlap`.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquareTorus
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
  {S : Finset ((ZMod L × ZMod L) × Bool)}

/-- The gauge transformation by `k` as a permutation of the configurations. -/
def transform (k : 𝒱 → G) : Equiv.Perm (ℰ → G) where
  toFun := gaugeAct (Λ := squareTorus L) k
  invFun := gaugeAct (Λ := squareTorus L) k⁻¹
  left_inv z := by rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  right_inv z := by rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]

/-- Let `L > 1`, let `x` be a normalized ground state, and `y` a unit vector that is a product
across `D`. If `D` contains exactly one link of each pair `cornerPair i`, `i ∈ S`, then
`|G| ^ m * |⟨y, x⟩|² ≤ 1` for some `m` with `|S| ≤ 8 m`. -/
theorem separated_overlap (hL : 1 < L)
    (hS : ∀ i ∈ S, ¬ ((cornerPair i).1 ∈ D ↔ (cornerPair i).2 ∈ D))
    (hx : x ∈ 𝓦) (hn : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (f : RegionConfig 𝕏 D → ℂ) (g : ComplConfig 𝕏 D → ℂ)
    (hf : ∀ t, y t = f (cutEquiv 𝕏 D t).1 * g (cutEquiv 𝕏 D t).2) :
    ∃ m : ℕ, S.card ≤ 8 * m ∧ (Fintype.card G : ℝ) ^ m * ‖⟪y, x⟫_ℂ‖ ^ 2 ≤ 1 := by
  let : Fact (1 < L) := ⟨hL⟩
  obtain ⟨T, ht, hp⟩ := exists_signals G bend hS
  have hu := mem_doubleCode.1 hx
  have hb := Crossing.orbit_fidelity (cutEquiv 𝕏 D)
    (fun t : T → G ↦ transform (signal T t)) (IsFlat (squareTorusPlaquettes L))
    hn hy hu.flat (fun t ↦ hu.gauge _) hp f g hf
  rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at hb
  exact ⟨_, by simpa only [Fintype.card_bool] using ht, hb⟩

end LGT.QuantumDouble

end

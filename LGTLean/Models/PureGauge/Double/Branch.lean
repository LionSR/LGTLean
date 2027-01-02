/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Separated
import LGTLean.Net.Crossing.ConnectedCuts

/-!
# The overlap with the ground space of one branch of an adaptive circuit

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

In a branch of an adaptive circuit, given by a sequence of outcomes, the join count
`work (joinCost Γ) c z` is the sum of `|b| - 1` over the cells `b` used. Let `u` be the normalized
output of the branch on a product vector, and `v` a normalized ground state.

Let `L > 1`, and let the join count be at most `w`. Then

    |⟨u, v⟩|² ≤ |G| ^ (-⌈(2 L² - 1 - w) / 8⌉),

where a negative exponent is replaced by `0`. Hence an overlap larger than `1 / |G|` requires a join
count of at least `2 L² - 1`, the number of pairs needed to connect all `2 L²` links. Neither the
geometry of the cells nor the dimensions of the intermediate registers nor the probability of the
branch enter.

If the join count is small, the output is a product across a cut `D` which splits many of the pairs
`LGT.SquareTorus.cornerPair i` of links with a common vertex (`QuantumCircuit.Cut.product_cut`), and
`LGT.QuantumDouble.separated_overlap` applies.

## Main definitions

* `LGT.QuantumDouble.joinExponent`: the exponent.

## Main results

* `LGT.QuantumDouble.join_weight`: the bound on the overlap.
* `LGT.QuantumDouble.joins_needed`: the lower bound on the join count.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquareTorus
open QuantumCircuit QuantumCircuit.Cut
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

variable {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}
  {K : Finset ((ZMod L × ZMod L) × Bool) → (((ZMod L × ZMod L) × Bool) → Type) →
    (((ZMod L × ZMod L) × Bool) → Type) → Type 1}
  [QuantumCircuit.GateFamily K] {X : ((ZMod L × ZMod L) × Bool) → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {u v : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}
  {m w : ℕ}

/-- The exponent `⌈(2 L² - 1 - w) / 8⌉`, or `0` if `w ≥ 2 L² - 1`. -/
def joinExponent (L w : ℕ) := (2 * L ^ 2 + 6 - w) / 8

/-- Let `L > 1`. If a branch of an adaptive circuit with join count at most `w`, applied to a
product vector, has the normalized output `u`, then `|⟨u, v⟩|² ≤ |G| ^ (-joinExponent L w)`
for every normalized ground state `v`. -/
theorem join_weight (hL : 1 < L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏) (z : c.Index)
    (hw : work (joinCost Γ) c z ≤ w) (α : ℂ) (f : ∀ i, X i → ℂ)
    (he : u.ofLp = α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) (hu : ‖u‖ = 1)
    (hv : v ∈ 𝓦) (hn : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ((Fintype.card G : ℝ) ^ joinExponent L w)⁻¹ := by
  obtain ⟨D, S, hs, hd, hp⟩ :=
    product_cut ((0, 0), false) cornerPair corner_connected c z
  have ht : Factors 𝕏 D u.ofLp := he.symm ▸ hp ev f α
  obtain ⟨a, b, hab⟩ := ht
  obtain ⟨m, hm, hh⟩ := separated_overlap hL hd hv hn hu a b hab
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, ← sq] at hs
  have hle : joinExponent L w ≤ m := by unfold joinExponent; omega
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hle) (sq_nonneg _)).trans hh

/-- Let `L > 1`. If the normalized output `u` of a branch on a product vector has overlap
`|⟨u, v⟩|² > 1 / |G|` with a normalized ground state `v`, then the join count of the branch is at
least `2 L² - 1`. -/
theorem joins_needed (hL : 1 < L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏) (z : c.Index)
    (α : ℂ) (f : ∀ i, X i → ℂ)
    (he : u.ofLp = α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) (hu : ‖u‖ = 1)
    (hv : v ∈ 𝓦) (hn : ‖v‖ = 1) (hf : (Fintype.card G : ℝ)⁻¹ < ‖⟪u, v⟫_ℂ‖ ^ 2) :
    2 * L ^ 2 - 1 ≤ work (joinCost Γ) c z := by
  by_contra! h
  have hm : 1 ≤ joinExponent L (work (joinCost Γ) c z) := by unfold joinExponent; omega
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hle := pow_le_pow_right₀ hq hm
  rw [pow_one] at hle
  exact hf.not_ge ((join_weight hL ev c z le_rfl α f he hu hv hn).trans
    (inv_anti₀ (by positivity) hle))

end LGT.QuantumDouble

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.SchmidtBounds
import LGTLean.Gauge.Lattices.TreeAveraging
import LGTLean.Net.Crossing.Untouched
import LGTLean.Net.Crossing.RankOne

/-!
# The overlap with the ground space for a small number of gates

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

In a branch of an adaptive circuit, given by a sequence of outcomes, the join count
`work (joinCost Γ) c z` is the sum of `|b| - 1` over the cells `b` used. Let `u` be the normalized
output of the branch on a product vector, and `v` a normalized ground state. If the join count is at
most `w`, then

    |⟨u, v⟩|² ≤ |G| ^ (-(L² - max 1 w)),

with the exponent `0` for `w ≥ L²`. For `w = 0` this is the exact maximum for product vectors
(`LGT.QuantumDouble.best_product`). For small `w` it is stronger than the bound
`LGT.QuantumDouble.join_weight`.

At least `2 (L² - w)` links are not touched by a gate on two or more registers. By averaging over
the sets `D` that are spanning trees of the torus and of its dual lattice, some `D` contains at
least `L² - max 1 w` of them. The state `u` is a product across this set of links, while every
ground state has the largest possible Schmidt rank across it, with equal Schmidt coefficients
(`LGT.SquareTorus.TwoForests.rank_bound`).

## Main results

* `LGT.QuantumDouble.untouched_weight`.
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

private theorem rounded_average {n w i d : ℕ} (hn : 0 < n)
    (hi : n * 2 ≤ i + 2 * w) (hd : (n - 1) * i ≤ n * 2 * d) :
    n - max 1 w ≤ d := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst n
  rw [Nat.succ_sub_one] at hd
  have h := Nat.mul_le_mul_left a hi
  by_cases hw : w = 0
  · subst w
    rw [max_eq_left (by decide : (0 : ℕ) ≤ 1), Nat.succ_sub_one]
    by_contra! he
    nlinarith [Nat.mul_le_mul_left (a + 1) (Nat.succ_le_of_lt he)]
  rw [max_eq_right (Nat.one_le_iff_ne_zero.2 hw)]
  by_contra! he
  have hh : w + d ≤ a := by omega
  nlinarith [Nat.mul_le_mul_left (a + 1) hh, Nat.pos_of_ne_zero hw]

/-- Let a branch of an adaptive circuit with join count at most `w` map a product vector to a
multiple of the unit vector `u`. Then `|⟨u, v⟩|² ≤ |G| ^ (-(L² - max 1 w))` for every
normalized ground state `v`, where the exponent is `0` if `w ≥ L²`. -/
theorem untouched_weight (ev : Interpretation K) (c : Circuit Γ K X 𝕏) (z : c.Index)
    (hw : work (joinCost Γ) c z ≤ w) (α : ℂ) (f : ∀ i, X i → ℂ)
    (he : u.ofLp = α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) (hu : ‖u‖ = 1)
    (hv : v ∈ 𝓦) (hn : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ((Fintype.card G : ℝ) ^ (L ^ 2 - max 1 w))⁻¹ := by
  obtain ⟨I, hi, ht⟩ := untouched c z
  obtain ⟨D, hd, hD⟩ := exists_tree_inter I
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, ← sq] at hi
  have hle : L ^ 2 - max 1 w ≤ (D ∩ I).card := rounded_average
    (pow_pos (NeZero.pos L) _) (by omega) hD
  have hf : Factors 𝕏 (D ∩ I) u.ofLp := he.symm ▸
    product_of_relations ev c z (ht _ inter_subset_right) f α
  have hh := (hd.1.mono (inter_subset_left (s₁ := D) (s₂ := I))).rank_bound hv hn hu
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  rw [norm_inner_symm, ← one_div, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hle) (sq_nonneg _)).trans
    (hh.trans ?_)
  exact_mod_cast hf.rank

end LGT.QuantumDouble

end

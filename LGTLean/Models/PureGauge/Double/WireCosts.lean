/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WireGraph

/-!
# A lower bound on the number of gates for registers of bounded size

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

In a branch of an adaptive circuit, given by a sequence of outcomes, the join count
`work (joinCost Γ) c z` is the sum of `|b| - 1` over the cells `b` used. Let `u` be the normalized
output of the branch on a product vector, and `v` a normalized ground state. Suppose that all gates
of the branch act on at most `a ≥ 1` registers, that all intermediate registers have dimension at
most `|G| ^ b`, `b ≥ 1`, and that `L ≥ 40 a b`. Let `N = 2 L²` be the number of links. If
`|⟨u, v⟩|² > |G| ^ (-(k + 1))`, then the join count `w` of the branch satisfies

    w ≥ N - 1 + N / (200 a b ^ 2) - 6 k.

The term `N - 1` is needed to connect all registers, and the next one is caused by the bounded size
of the registers. The bound does not depend on the geometry of the cells, on the depth, or on the
probability of the branch.

The two bounds in `LGTLean.Models.PureGauge.Double.WireGraph` are combined, for classes of
`(20 a b) ^ 2` output registers.

## Main definitions

* `LGT.QuantumDouble.blockCost`: the number `200 a b ^ 2`.

## Main results

* `LGT.QuantumDouble.memory_work`: the lower bound.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquareTorus
open QuantumCircuit QuantumCircuit.Cut QuantumCircuit.Wiring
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

variable {a b k : ℕ} {d : Diagram ((ZMod L × ZMod L) × Bool)}

/-- The number `200 a b ^ 2` of links for which one additional join is needed in the lower bound. -/
def blockCost (a b : ℕ) := 200 * a * b ^ 2

/-- Let `BoundaryCost d b k` hold, and let the diagram `d` have gates on at most `a` registers
and join count at most `w`. If `a, b ≥ 1` and `40 a b ≤ L`, then
`(B + 1) * 2 L² ≤ B (w + 1 + 6 k)` for `B = 200 a b ^ 2`. -/
theorem BoundaryCost.work (h : BoundaryCost d b k) (hd : d.Budget a w)
    (ha : 0 < a) (hb : 0 < b) (hL : 40 * a * b ≤ L) :
    (blockCost a b + 1) * (2 * L ^ 2) ≤ blockCost a b * (w + 1 + 6 * k) := by
  let r := 20 * a * b
  let t := blockCost a b
  have ht : 0 < t := by unfold t blockCost; positivity
  obtain ⟨g, hg, hm⟩ := h.partition hd ha ht
  have hr : 2 * r ≤ L := by unfold r; rwa [← mul_assoc, ← mul_assoc]
  have he : 2 * a * t = r ^ 2 := by unfold t blockCost r; ring
  let C := splits d.ends g
  have hh := h.boundary g hr (fun x ↦ (hg x).trans_eq he)
  have hx : 2 * (2 * L ^ 2) ≤ t * (2 * k + C) := by
    refine (Nat.mul_le_mul_left 2 hh).trans ?_
    have h0 : 2 * k + b * C ≤ b * (2 * k + C) := by
      rw [mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hb) _
    refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r (Nat.mul_le_mul_left 5 h0))).trans_eq ?_
    unfold t blockCost r
    ring
  change (t + 1) * (2 * L ^ 2) ≤ t * (w + 1 + 6 * k)
  change t * (2 * L ^ 2 + C) ≤ t * (w + 1 + 4 * k) + 2 * L ^ 2 at hm
  linarith only [hm, hx]

/-- **A lower bound on the join count for bounded registers.** Let `a, b ≥ 1` and `40 a b ≤ L`.
Let a branch of an adaptive circuit, with gates on at most `a` registers and intermediate
registers of dimension at most `|G| ^ b`, map a product vector to a multiple of the unit
vector `u`. If `|⟨u, v⟩|² > |G| ^ (-(k + 1))` for a normalized ground state `v`, then the
join count `w` of the branch satisfies `(B + 1) * 2 L² ≤ B (w + 1 + 6 k)` with
`B = 200 a b ^ 2`. -/
theorem memory_work (ha : 0 < a) (hb : 0 < b) (hL : 40 * a * b ≤ L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏) (z : c.Index)
    (hc : Fits a (Fintype.card G ^ b) c z) (α : ℂ) (f : ∀ i, X i → ℂ)
    (he : u.ofLp = α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) (hu : ‖u‖ = 1)
    (hv : v ∈ 𝓦) (hn : ‖v‖ = 1)
    (hf : ((Fintype.card G : ℝ) ^ (k + 1))⁻¹ < ‖⟪u, v⟫_ℂ‖ ^ 2) :
    (blockCost a b + 1) * (2 * L ^ 2) ≤
      blockCost a b * (work (joinCost Γ) c z + 1 + 6 * k) := by
  obtain ⟨d, hd, hr⟩ := branch_diagram ha ev c z hc α f he
  have hl : 10 ≤ L := le_trans (by
    have := Nat.le_mul_of_pos_right (40 * a) hb
    omega) hL
  exact (boundary_cost (d := d) hl hr hu hv hn hf).work hd ha hb hL

end LGT.QuantumDouble

end

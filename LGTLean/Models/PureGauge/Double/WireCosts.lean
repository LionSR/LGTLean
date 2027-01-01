/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WireGraph

/-!
# Extra joins forced by limited wire memory

Write `N = 2 L²`. At arity at most `a` and at most `b` group symbols
per wire, any branch above squared overlap `q^(-k-1)` pays at least

`N - 1 + ceil(N / (200 a b²)) - 6 k`

joins for `L ≥ 40 a b`. This applies to arbitrary geometry and to
outcomes of arbitrarily small nonzero probability.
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

/-- Number of output terminals per unit of excess work in the lower bound. -/
def blockCost (a b : ℕ) := 200 * a * b ^ 2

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

/-- **Join versus memory tradeoff.** The bounds on arity and intermediate
dimension are branchwise. No depth restriction or lower bound on the
probability of obtaining the selected outcome is required. -/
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

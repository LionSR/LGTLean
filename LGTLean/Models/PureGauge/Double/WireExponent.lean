/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WireCosts

/-!
# The overlap with the ground space for registers of bounded size

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

In a branch of an adaptive circuit, given by a sequence of outcomes, the join count
`work (joinCost Γ) c z` is the sum of `|b| - 1` over the cells `b` used. Let `u` be the normalized
output of the branch on a product vector, and `v` a normalized ground state. Suppose that all gates
of the branch act on at most `a ≥ 1` registers, that all intermediate registers have dimension at
most `|G| ^ b`, `b ≥ 1`, and that `L ≥ 40 a b`. Let `N = 2 L²` be the number of links and

    M = N + ⌈N / (200 a b ^ 2)⌉    (`memoryThreshold L a b`).

If the join count of the branch is at most `w`, then

    |⟨u, v⟩|² ≤ |G| ^ (-⌈(M - 1 - w) / 6⌉),

with the exponent `0` for `w ≥ M - 1`. For `w = N - 1`, the number needed to connect all registers,
the exponent is `⌈N / (1200 a b ^ 2)⌉`. This restates `LGT.QuantumDouble.memory_work`.

## Main definitions

* `LGT.QuantumDouble.memoryThreshold`, `LGT.QuantumDouble.memoryExponent`.

## Main results

* `LGT.QuantumDouble.memory_weight`: the bound on the overlap.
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

variable {a b k : ℕ}

/-- The number `2 L² + ⌈2 L² / (200 a b ^ 2)⌉`. For gates on at most `a` registers and registers of
dimension at most `|G| ^ b`, with `40 a b ≤ L`, an overlap larger than `1 / |G|` with a ground state
requires a join count of at least this number minus one. -/
def memoryThreshold (L a b : ℕ) : ℕ :=
  2 * L ^ 2 + (2 * L ^ 2 + blockCost a b - 1) / blockCost a b

omit [NeZero L] in
/-- For `a, b ≥ 1` the threshold is at most `w` if and only if `(B + 1) * 2 L² ≤ B w` with
`B = 200 a b ^ 2`. -/
theorem memoryThreshold_le (ha : 0 < a) (hb : 0 < b) :
    memoryThreshold L a b ≤ w ↔
      (blockCost a b + 1) * (2 * L ^ 2) ≤ blockCost a b * w := by
  let n := 2 * L ^ 2
  let t := blockCost a b
  have ht : 0 < t := by unfold t blockCost; positivity
  change n + (n + t - 1) / t ≤ w ↔ (t + 1) * n ≤ t * w
  have he : t * ((n + t - 1) / t) + (n + t - 1) % t = n + t - 1 := Nat.div_add_mod ..
  have hm := Nat.mod_lt (n + t - 1) ht
  constructor
  · intro h
    refine le_trans ?_ (Nat.mul_le_mul_left t h)
    rw [mul_add, add_mul, one_mul]
    omega
  intro h
  by_contra! hh
  have hi := Nat.mul_le_mul_left t hh
  rw [Nat.mul_succ, mul_add] at hi
  rw [add_mul, one_mul] at h
  omega

/-- The exponent `⌈(M - 1 - w) / 6⌉` with `M = memoryThreshold L a b`, or `0` if `w ≥ M - 1`. -/
def memoryExponent (L a b w : ℕ) : ℕ :=
  (memoryThreshold L a b - (w + 1) + 5) / 6

omit [NeZero L] in
/-- The exponent is at most `k` if and only if `memoryThreshold L a b ≤ w + 1 + 6 k`. -/
theorem memoryExponent_le :
    memoryExponent L a b w ≤ k ↔ memoryThreshold L a b ≤ w + 1 + 6 * k := by
  unfold memoryExponent
  omega

/-- Let `a, b ≥ 1` and `40 a b ≤ L`. Let a branch of an adaptive circuit, with gates on at most `a`
registers, intermediate registers of dimension at most `|G| ^ b` and join count at most `w`, map a
product vector to a multiple of the unit vector `u`. Then
`|⟨u, v⟩|² ≤ |G| ^ (-memoryExponent L a b w)` for every normalized ground state `v`. -/
theorem memory_weight (ha : 0 < a) (hb : 0 < b) (hL : 40 * a * b ≤ L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏) (z : c.Index)
    (hc : Fits a (Fintype.card G ^ b) c z) (hw : work (joinCost Γ) c z ≤ w)
    (α : ℂ) (f : ∀ i, X i → ℂ)
    (he : u.ofLp = α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) (hu : ‖u‖ = 1)
    (hv : v ∈ 𝓦) (hn : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ((Fintype.card G : ℝ) ^ memoryExponent L a b w)⁻¹ := by
  cases h : memoryExponent L a b w with
  | zero =>
    rw [pow_zero, inv_one]
    exact pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans_eq (by rw [hu, hn, one_mul]))
  | succ k =>
    by_contra! hf
    have hh := (memoryThreshold_le ha hb).2 (memory_work ha hb hL ev c z hc α f he hu hv hn hf)
    have ht : memoryExponent L a b w ≤ k := memoryExponent_le.2 (by omega)
    omega

end LGT.QuantumDouble

end

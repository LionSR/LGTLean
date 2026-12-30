/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WireCosts

/-!
# A fidelity exponent above the connectivity threshold

At exactly `N-1` joins, with `N = 2 L²`, the exponent is
`ceil(N / (1200 a b²))`. Every six additional joins can save at
most one unit of this exponent.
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

/-- Minimum number of joins plus one above inverse group order fidelity. -/
def memoryThreshold (L a b : ℕ) : ℕ :=
  2 * L ^ 2 + (2 * L ^ 2 + blockCost a b - 1) / blockCost a b

omit [NeZero L] in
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

/-- Extra work due to the wire bound, in units of squared fidelity. -/
def memoryExponent (L a b w : ℕ) : ℕ :=
  (memoryThreshold L a b - (w + 1) + 5) / 6

omit [NeZero L] in
theorem memoryExponent_le :
    memoryExponent L a b w ≤ k ↔ memoryThreshold L a b ≤ w + 1 + 6 * k := by
  unfold memoryExponent
  omega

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

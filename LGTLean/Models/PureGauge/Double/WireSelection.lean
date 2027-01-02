/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WireExponent
import LGTLean.Models.PureGauge.Double.Selection

/-!
# The weight in the ground space for adaptive circuits with bounded registers

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let an adaptive circuit, whose gates may depend on earlier outcomes, be applied to a mixture of
product states. Each sequence of outcomes, a branch, has a join count, the sum of `|b| - 1` over the
cells `b` used. Let `a, b ≥ 1`, `L ≥ 40 a b`, and `N = 2 L²`, and let `S` be a set of branches whose
gates act on at most `a` registers, whose intermediate registers have dimension at most `|G| ^ b`,
and whose join count is at most `w`. Then the sum of the output states of the branches in `S` has
weight in the ground space at most

    |G| ^ (-⌈(N - 1 - w + ⌈N / (200 a b ^ 2)⌉) / 6⌉)

times its trace, with the exponent `0` if the numerator is negative
(`LGT.QuantumDouble.memoryExponent`). If all branches are kept and a cell of cost `c` has at most
`c m + 1` registers, then a weight larger than `|G| ^ (-(k + 1))` requires

    N + ⌈N / (200 a b ^ 2)⌉ ≤ (gate count) * m + 1 + 6 k.

## Main results

* `LGT.QuantumDouble.memory_selection_weight`, `LGT.QuantumDouble.memory_channel_weight`,
  `LGT.QuantumDouble.memory_gate_lower`.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquareTorus
open QuantumCircuit QuantumCircuit.Cut QuantumCircuit.Wiring ManyBody.Crossing
open scoped Matrix.Norms.L2Operator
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

variable {a b k : ℕ} {ρ : Matrix (Config X) (Config X) ℂ}

/-- Let `a, b ≥ 1` and `40 a b ≤ L`. Let `S` be a set of branches of an adaptive circuit with
gates on at most `a` registers, intermediate registers of dimension at most `|G| ^ b` and
join count at most `w`. On a mixture of product states, the sum of the output states of the
branches in `S` has weight in the ground space at most `|G| ^ (-memoryExponent L a b w)`
times its trace. -/
theorem memory_selection_weight (ha : 0 < a) (hb : 0 < b) (hL : 40 * a * b ≤ L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏) (S : Finset c.Index)
    (hc : ∀ z ∈ S, Fits a (Fintype.card G ^ b) c z)
    (hw : ∀ z ∈ S, work (joinCost Γ) c z ≤ w) (hρ : ProductMixture X ρ) :
    BandWeightLE 𝓦 (((Fintype.card G : ℝ) ^ memoryExponent L a b w)⁻¹)
      (selectBranches ev c S ρ) := by
  refine BandWeightLE.of_branches (by positivity) ev c S hρ ?_
  exact fun z hz α f _ he hu _ hv hn ↦
    memory_weight ha hb hL ev c z (hc z hz) (hw z hz) α f he hu hv hn

/-- Let `a, b ≥ 1` and `40 a b ≤ L`. Let an adaptive circuit of trace-preserving gates on at
most `a` registers, with intermediate registers of dimension at most `|G| ^ b`, in which a
cell of cost `c` has at most `c m + 1` registers, be applied to a mixture of product states
of trace one. Its output has weight at most `|G| ^ (-memoryExponent L a b (n m))` in the
ground space, where `n` is the gate count. -/
theorem memory_channel_weight (ha : 0 < a) (hb : 0 < b) (hL : 40 * a * b ≤ L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏)
    (hc : ∀ z, Fits a (Fintype.card G ^ b) c z)
    (hm : ∀ j, (Γ.cell j).card ≤ Γ.cost j * m + 1)
    (ht : c.Forall ev KrausFamily.IsTP) (hρ : ProductMixture X ρ) (htr : ρ.trace = 1) :
    ((𝓦).starProjectionMatrix * c.map ev ρ).trace.re ≤
      ((Fintype.card G : ℝ) ^ memoryExponent L a b (c.gateCount * m))⁻¹ := by
  have h := memory_selection_weight ha hb hL ev c univ (fun z _ ↦ hc z)
    (fun z _ ↦ work_le_gateCount (w := joinCost Γ) (t := m)
      (fun j ↦ Nat.sub_le_iff_le_add.2 (hm j)) c z) hρ
  rw [selectBranches_univ] at h
  exact h.probability ((c.trace_map ev ht ρ).trans htr)

/-- **A lower bound on the gate count for bounded registers.** Under the hypotheses of
`memory_channel_weight`, if the output has a weight larger than `|G| ^ (-(k + 1))` in the ground
space, then the gate count `n` satisfies `memoryThreshold L a b ≤ n m + 1 + 6 k`. For two-site gates
of cost one, `a = 2` and `m = 1`. -/
theorem memory_gate_lower (ha : 0 < a) (hb : 0 < b) (hL : 40 * a * b ≤ L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏)
    (hc : ∀ z, Fits a (Fintype.card G ^ b) c z)
    (hm : ∀ j, (Γ.cell j).card ≤ Γ.cost j * m + 1)
    (ht : c.Forall ev KrausFamily.IsTP) (hρ : ProductMixture X ρ) (htr : ρ.trace = 1)
    (hf : ((Fintype.card G : ℝ) ^ (k + 1))⁻¹ <
      ((𝓦).starProjectionMatrix * c.map ev ρ).trace.re) :
    memoryThreshold L a b ≤ c.gateCount * m + 1 + 6 * k := by
  rw [← memoryExponent_le]
  by_contra! h
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  exact hf.not_ge ((memory_channel_weight ha hb hL ev c hc hm ht hρ htr).trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hq h)))

end LGT.QuantumDouble

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Branch
import LGTLean.Models.PureGauge.Double.Untouched
import LGTLean.Net.Crossing.Mixture

/-!
# The weight in the ground space after the selection of outcomes

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let an adaptive circuit, whose gates may depend on earlier outcomes, be applied to a mixture `ρ` of
product states. Each sequence `z` of outcomes, a branch, has a Kraus operator and a join count, the
sum of `|b| - 1` over the cells `b` used. Let `S` be a set of branches with join count at most `w`,
and `σ` the sum of the unnormalized output states of the branches in `S`. For `L > 1`

    Re tr (P σ) ≤ |G| ^ (-max (L² - max 1 w) ⌈(2 L² - 1 - w) / 8⌉) * Re tr σ ,

where `P` is the projection onto the ground space and negative exponents are replaced by `0`. So the
bound holds for the probability conditioned on the outcomes in `S`. If all outcomes are kept, and a
gate on `m + 1` registers costs at least one, one obtains bounds in terms of the gate count. In
particular a weight larger than `1 / |G|` requires `(gate count) * m ≥ 2 L² - 1`.

The bounds for single branches are `LGT.QuantumDouble.join_weight` and
`LGT.QuantumDouble.untouched_weight`.

## Main definitions

* `LGT.QuantumDouble.workLimit`: the factor in the displayed inequality.

## Main results

* `LGT.QuantumDouble.selection_weight`, `LGT.QuantumDouble.channel_weight`,
  `LGT.QuantumDouble.gate_lower`.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquareTorus
open QuantumCircuit QuantumCircuit.Cut ManyBody.Crossing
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

variable {ρ : Matrix (Config X) (Config X) ℂ}

/-- The bound `q ^ (-max (L² - max 1 w) (joinExponent L w))` on the weight in the ground space
for the join count `w`. -/
def workLimit (q L w : ℕ) : ℝ :=
  ((q : ℝ) ^ max (L ^ 2 - max 1 w) (joinExponent L w))⁻¹

/-- **Selected outcomes.** Let `L > 1`, and let `S` be a set of branches of an adaptive circuit with
join count at most `w` each. On a mixture of product states, the sum of the output states of the
branches in `S` has weight in the ground space at most `workLimit |G| L w` times its trace. -/
theorem selection_weight (hL : 1 < L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏) (S : Finset c.Index)
    (hw : ∀ z ∈ S, work (joinCost Γ) c z ≤ w) (hρ : ProductMixture X ρ) :
    BandWeightLE 𝓦 (workLimit (Fintype.card G) L w) (selectBranches ev c S ρ) := by
  refine BandWeightLE.of_branches (by unfold workLimit; positivity) ev c S hρ ?_
  intro z hz α f u he hu v hv hn
  unfold workLimit
  rcases le_total (L ^ 2 - max 1 w) (joinExponent L w) with h | h
  · rw [max_eq_right h]
    exact join_weight hL ev c z (hw z hz) α f he hu hv hn
  rw [max_eq_left h]
  exact untouched_weight ev c z (hw z hz) α f he hu hv hn

/-- Let `L > 1`, and let an adaptive circuit of trace-preserving gates, in which a cell of cost
`c` has at most `c m + 1` registers, be applied to a mixture of product states of trace one.
Its output has weight at most `workLimit |G| L (n m)` in the ground space, where `n` is the
gate count. -/
theorem channel_weight (hL : 1 < L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏)
    (hm : ∀ b, (Γ.cell b).card ≤ Γ.cost b * m + 1)
    (ht : c.Forall ev KrausFamily.IsTP) (hρ : ProductMixture X ρ) (htr : ρ.trace = 1) :
    ((𝓦).starProjectionMatrix * c.map ev ρ).trace.re ≤
      workLimit (Fintype.card G) L (c.gateCount * m) := by
  have h := selection_weight hL ev c univ (fun z _ ↦ work_le_gateCount
    (w := joinCost Γ) (t := m) (fun b ↦ Nat.sub_le_iff_le_add.2 (hm b)) c z) hρ
  rw [selectBranches_univ] at h
  exact h.probability ((c.trace_map ev ht ρ).trans htr)

/-- **A lower bound on the gate count.** Let `L > 1`, and let an adaptive circuit of
trace-preserving gates, in which a cell of cost `c` has at most `c m + 1` registers, be
applied to a mixture of product states of trace one. If the output has a weight larger than
`1 / |G|` in the ground space, then the gate count `n` satisfies `n m ≥ 2 L² - 1`. -/
theorem gate_lower (hL : 1 < L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏)
    (hm : ∀ b, (Γ.cell b).card ≤ Γ.cost b * m + 1)
    (ht : c.Forall ev KrausFamily.IsTP) (hρ : ProductMixture X ρ) (htr : ρ.trace = 1)
    (hf : (Fintype.card G : ℝ)⁻¹ < ((𝓦).starProjectionMatrix * c.map ev ρ).trace.re) :
    2 * L ^ 2 - 1 ≤ c.gateCount * m := by
  by_contra! h
  have hj : 1 ≤ joinExponent L (c.gateCount * m) := by unfold joinExponent; omega
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  apply hf.not_ge
  apply (channel_weight hL ev c hm ht hρ htr).trans
  apply inv_anti₀ (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀ hq (hj.trans (le_max_right
    (L ^ 2 - max 1 (c.gateCount * m)) _))

end LGT.QuantumDouble

end

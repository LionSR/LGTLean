/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Branch
import LGTLean.Models.PureGauge.Double.Untouched
import LGTLean.Net.Crossing.Mixture

/-!
# Finite-group quantum-double preparation with arbitrary postselection

Combine two independent restrictions on a single branch. Unvisited
wires dominate the estimate near product input. Residual disconnection
dominates close to full coverage. A probability bound for an entire
band follows for every selection of outcomes.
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

/-- Use the larger of the two certified exponents. -/
def workLimit (q L w : ℕ) : ℝ :=
  ((q : ℝ) ^ max (L ^ 2 - max 1 w) (joinExponent L w))⁻¹

/-- **Arbitrary selected outcomes.** The total ground-space mass is at
most `workLimit` times the probability of the selection. Only selected
paths need obey the work bound. -/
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

/-- A trace-preserving adaptive circuit with a separable input.
One unit of gate cost permits up to `m` joins. -/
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

/-- **Any geometry and arbitrary free one-wire operations.** Above
inverse group order, gates of arity at most `m + 1` and positive cost
must pay for at least `2 L² - 1` joins. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.WireExponent
import LGTLean.Models.PureGauge.Double.Selection

/-!
# Wire memory lower bounds for adaptive channels and selections

The threshold and its exponential tail hold for any mixture of
products. The tests are against the entire code projector.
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

/-- Ground-space mass after selecting outcomes, relative to the
probability of the selection. Only selected branches need fit. -/
theorem memory_selection_weight (ha : 0 < a) (hb : 0 < b) (hL : 40 * a * b ≤ L)
    (ev : Interpretation K) (c : Circuit Γ K X 𝕏) (S : Finset c.Index)
    (hc : ∀ z ∈ S, Fits a (Fintype.card G ^ b) c z)
    (hw : ∀ z ∈ S, work (joinCost Γ) c z ≤ w) (hρ : ProductMixture X ρ) :
    BandWeightLE 𝓦 (((Fintype.card G : ℝ) ^ memoryExponent L a b w)⁻¹)
      (selectBranches ev c S ρ) := by
  refine BandWeightLE.of_branches (by positivity) ev c S hρ ?_
  exact fun z hz α f _ he hu _ hv hn ↦
    memory_weight ha hb hL ev c z (hc z hz) (hw z hz) α f he hu hv hn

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

/-- **Gate versus memory tradeoff for the full channel.** With one
unit-cost two-site gate per interaction, take `a = 2` and `m = 1`. -/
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

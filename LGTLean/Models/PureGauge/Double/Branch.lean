/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Separated
import LGTLean.Net.Crossing.ConnectedCuts

/-!
# An area exponent for branches of arbitrary adaptive circuits

With `N = 2 L²` physical wires, charge each gate its number of wires
minus one. A branch of work `w` has squared fidelity at most
`q^(-ceil((N-1-w)/8))` up to saturation at one. Geometry, intermediate
dimensions, and postselection probabilities are unrestricted.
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

/-- Loss exponent from joins missing on a particular branch. -/
def joinExponent (L w : ℕ) := (2 * L ^ 2 + 6 - w) / 8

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

/-- Above inverse group order fidelity, the branch must pay for at least
`2 L² - 1` joins. -/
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

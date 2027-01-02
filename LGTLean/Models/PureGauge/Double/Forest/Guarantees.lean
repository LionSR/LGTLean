/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Preparation
import LGTLean.Models.PureGauge.Double.Pinned.Cutoff
import LGTLean.Gauge.Lattices.SquareTorusWindings

/-!
# Joint energy and success guarantees on a square torus

All statements refer to the same output of one unitary on the
physical links. The input has no correlations.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit QuantumCircuit.UnitaryCircuit ManyBody.Visibility

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}
variable [Fintype G] [DecidableEq G] {d w : ℕ} {c : QuantumCircuit.UnitaryCircuit Γ (fun _ ↦ G)}

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
local notation "𝓗" => twoFieldHamiltonian (G := G) (squareTorus L) (squareTorusPlaquettes L) 0 1 1 0
local notation "ψ" => Pinned.state G (squareTorus L)
local notation "ρ" => Pinned.density G (squareTorus L)

local notation "q" => Fintype.card G
local notation "𝓡" => roots L r

/-- Root separation controls the exact squared weight in the full code. -/
theorem ground_weight (hr : 0 < r) :
    ‖(𝓦).starProjection (ψ 𝓡)‖ ^ 2 = (q : ℝ)⁻¹ ^ (chunks L r ^ 2 - 1) := by
  rw [Pinned.weight Z2.squareTorus_connected, roots_card hr]

theorem low (hr : 0 < r) (hk : chunks L r ^ 2 ≤ 1 ∨ chunks L r ^ 2 ≤ k) :
    ψ 𝓡 ∈ spectralSubspace 𝓗 (Set.Iic (k : ℝ)) := by
  apply Pinned.cutoff
  rwa [roots_card hr]

theorem attains (hr : 0 < r) (hc : Costed Γ d w (encode (G := G) r))
    {F : ℝ} (hf : F ≤ (q : ℝ)⁻¹ ^ (chunks L r ^ 2 - 1)) :
    Attains Γ 𝕏 𝓦 F d := by
  obtain ⟨c, hd, _, p, he⟩ := prepare hc
  exact .of_projection (hf.trans_eq (ground_weight hr).symm) Pinned.norm_state c hd p he

theorem certain (hr : 0 < r) (hc : Costed Γ d w (encode (G := G) r))
    (hk : chunks L r ^ 2 ≤ 1 ∨ chunks L r ^ 2 ≤ k) :
    Attains Γ 𝕏 (spectralSubspace 𝓗 (Set.Iic (k : ℝ))) 1 d := by
  obtain ⟨c, hd, _, p, he⟩ := prepare hc
  exact .of_unitary le_rfl (low hr hk) Pinned.norm_state c hd p he

/-- **Simultaneous upper bounds.** Exact ground probability, mean
energy, and every energy window. Use with `nearest`, `fast` or `batched`
to turn root spacing into depth, range and gate count. -/
theorem guarantees (hr : 0 < r) (hc : Costed Γ d w (encode (G := G) r)) :
    let s := chunks L r ^ 2
    ∃ (c : UnitaryCircuit Γ 𝕏) (A : Matrix (ℰ → G) (ℰ → G) ℂ),
      c.depth ≤ d ∧ c.gateCount ≤ w ∧ Crossing.ProductMixture 𝕏 A ∧ A.trace = 1 ∧
        let B := c.op * A * c.opᴴ
        B = ρ 𝓡 ∧
        ((𝓦).starProjectionMatrix * B).trace.re = (q : ℝ)⁻¹ ^ (s - 1) ∧
        (toEuclideanLin.symm 𝓗 * B).trace.re = (if s ≤ 1 then 0 else s * (1 - (q : ℝ)⁻¹)) ∧
        ∀ (D : Set ℝ) [DecidablePred (· ∈ D)],
          (q : ℝ) ^ s * ((spectralSubspace 𝓗 D).starProjectionMatrix * B).trace.re =
            ∑ k ∈ range (s + 1) with ((k : ℕ) : ℝ) ∈ D, (Syndrome.ways q s k : ℝ) := by
  obtain ⟨c, A, hd, hw, hA, ht, he⟩ := output hc
  have hn : (roots L r).Nonempty := by
    rw [← card_pos, roots_card hr]
    unfold chunks
    positivity
  refine ⟨c, A, hd, hw, hA, ht, he, ?_, ?_, ?_⟩
  · rw [he, Pinned.ground Z2.squareTorus_connected, roots_card hr]
  · rw [he, Pinned.expectation Z2.squareTorus_connected, roots_card hr]
  intro D _
  rw [he, ← roots_card hr, Pinned.spectrum Z2.squareTorus_connected hn]

end LGT.QuantumDouble.Forest

end

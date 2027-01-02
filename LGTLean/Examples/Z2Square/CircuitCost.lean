/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.CircuitConversion
import LGTLean.Examples.Z2Square.GateProduct

/-!
# Two-sided resource estimates in the original signed-link model

The upper bound uses disjoint gates within a layer. Both lower bounds
allow arbitrary overlapping commuting gates in each layer.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields ManyBody.SpectralFlow.Regional

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ} {t d n s : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)
local notation "𝓜" => Matrix (TorusLink L L → ℤˣ) (TorusLink L L → ℤˣ) ℂ

variable {ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
  {χ Ω : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
  {ε F : ℝ}

/-- Even with unlimited depth, a short gate list has very small
squared overlap with every superposition in the band. -/
theorem UsesGates.fidelity
    (H : HasDressedCode (linkCode ψ) (2 * κ) (2 * b) (2 * J) (2 * h) g M)
    {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hu : UsesGates s d n U) (hs : 0 < s) (hΩ : IsProductState Ω)
    (hχ : χ ∈ Submodule.span ℂ (Set.range ψ)) (hn : ∑ u, ‖linkFun χ u‖ ^ 2 = 1)
    {r : ℕ} (hr : testRadius (g / 4) M ≤ r) (hk : n * (8 * (1 + (r + 2 * s)) ^ 2) ≤ L ^ 2) :
    ‖stateInner L (U Ω) χ‖ ^ 2 ≤ gateLoss 2 (g / 4) M r L := by
  let : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  have hw := output_norm hu.isCircuit.spreads hΩ
  obtain ⟨p, -, hp⟩ := hΩ
  obtain ⟨c, hc, he⟩ := hu.gate_product hs
  have hv : linkFun (U Ω) = c.op *ᵥ fun y ↦ ∏ e, p e (y e) := by
    rw [he, ← funext hp]
    exact linkFun_matrix rfl _
  rw [stateInner_eq_inner]
  exact H.gate_fidelity hr (fun _ ↦ Nat.zero_lt_one) (blocks_diameter _ (2 * s)) c
    ((Nat.mul_le_mul_right _ hc).trans hk) p hv hw (mem_linkCode hχ) (link_norm hn)

/-- One circuit realizes both bounds, with error measured in the norm
of the original state space. -/
theorem prepare_band
    (H : HasDressedCode (linkCode ψ) (2 * κ) (2 * b) (2 * J) (2 * h) g M)
    (hχ : χ ∈ Submodule.span ℂ (Set.range ψ)) (hn : ∑ u, ‖linkFun χ u‖ ^ 2 = 1)
    (hε : 0 < ε) (hs : 88 * dressingRadius (g / 4) M ε L < s) (hL : s ≤ L) :
    ∃ (D N : ℕ) (U : 𝓗 ≃ₗ[ℂ] 𝓗) (Ω : 𝓗), IsCircuit s D U ∧ UsesGates s D N U ∧
      IsProductState Ω ∧ D * s ≤ 68 * L ∧ N * s ^ 2 ≤ 848 * L ^ 2 ∧
        ‖(WithLp.toLp 2 (linkFun χ) : 𝓚) - WithLp.toLp 2 (linkFun (U Ω))‖ ≤ ε := by
  let r := (s - 1) / 88
  have hr : dressingRadius (g / 4) M ε L ≤ r := by unfold r; omega
  have hi : 1 ≤ r := (dressingRadius_pos ..).trans hr
  have ht : 88 * r < s := by unfold r; omega
  have ht' : s ≤ 4 * (44 * r) := by unfold r at *; omega
  obtain ⟨d, n, hp, hd, hg⟩ := H.preparation_cost (mem_linkCode hχ) hε hr
  rw [min_eq_right (show 44 * r ≤ L by omega)] at hp hd hg
  obtain ⟨D, U, Ω, hd', hu, hΩ, he⟩ := prepare_squares (link_norm hn) hp (s := s) (by omega)
  refine ⟨D, n, U, Ω, hu.isCircuit, hu, hΩ, ?_, ?_, he⟩
  · linarith only [hd, Nat.mul_le_mul hd' ht']
  · linarith only [hg, Nat.mul_le_mul_left n (Nat.pow_le_pow_left ht' 2)]

end LGT.Z2

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.CircuitCost
import LGTLean.Examples.AbelianFlow.EncodingOverhead

/-!
# The order of the depth and of the number of gates at a fixed overlap

Consider the toric code in two fields on the `L × L` torus and four low states `ψ_i`. Circuits
consist of layers of commuting gates on squares of side `s` and act on product states. Let
`0 < F < 1` be the required squared overlap with a unit vector `χ` in the span of the `ψ_i`. The
property `OptimalCircuits ψ g M F` states that for all `s` between a threshold
`squareThreshold g M F L` and `L` and every such `χ`

* there is a circuit with squared overlap at least `F`, depth `D ≤ 68 L/s` and number of gates
  `N ≤ 848 (L/s)²`;
* every circuit with squared overlap at least `F` has depth `D > c_F L/s`, where
  `c_F = depthFraction F`, and number of gates `N > (L/s)²/72`.

So depth and number of gates are of the orders `L/s` and `(L/s)²`. The threshold grows with `L` at
most like `log L · log log L`. We derive this property from the estimates
`LGT.AbelianFields.HasDressedCode` for large `L`.

## Main definitions

* `LGT.Z2.squareThreshold`, `LGT.Z2.OptimalCircuits`.

## Main results

* `LGT.Z2.optimalCircuits_of_code`.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ} {t d n s : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)
local notation "𝓜" => Matrix (TorusLink L L → ℤˣ) (TorusLink L L → ℤˣ) ℂ

variable {F : ℝ} {ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}

/-- The smallest side of the squares for which the construction of the circuit is stated, for the
squared overlap `F` and the constants `g`, `M`. -/
def squareThreshold (g M F : ℝ) (L : ℕ) := 2 * encodingDiameter (g / 4) M (1 - F) L + 1

/-- For every side `s` with `squareThreshold g M F L ≤ s ≤ L` and every unit vector `χ` in the
span of the four states: some circuit with gates of side `s` reaches the squared overlap `F` with
`D s ≤ 68 L` and `N s² ≤ 848 L²`; every circuit that reaches it has `D s > depthFraction F · L`;
and every circuit with at most `N` gates that reaches it has `72 N s² > L²`. -/
def OptimalCircuits (ψ : Fin 4 → 𝓗) (g M F : ℝ) : Prop :=
  ∀ s : ℕ, squareThreshold g M F L ≤ s → s ≤ L →
    ∀ χ ∈ Submodule.span ℂ (Set.range ψ), (∑ u, ‖linkFun χ u‖ ^ 2 = 1) →
      (∃ (D N : ℕ) (U : 𝓗 ≃ₗ[ℂ] 𝓗) (Ω : 𝓗), IsCircuit s D U ∧ UsesGates s D N U ∧
        IsProductState Ω ∧ D * s ≤ 68 * L ∧ N * s ^ 2 ≤ 848 * L ^ 2 ∧
        F ≤ ‖stateInner L (U Ω) χ‖ ^ 2) ∧
      (∀ (D : ℕ) (U : 𝓗 ≃ₗ[ℂ] 𝓗) (Ω : 𝓗), IsCircuit s D U → IsProductState Ω →
        F ≤ ‖stateInner L (U Ω) χ‖ ^ 2 → depthFraction F * L < (D : ℝ) * s) ∧
      ∀ (D N : ℕ) (U : 𝓗 ≃ₗ[ℂ] 𝓗) (Ω : 𝓗), UsesGates s D N U → IsProductState Ω →
        F ≤ ‖stateInner L (U Ω) χ‖ ^ 2 → L ^ 2 < 72 * N * s ^ 2

private theorem sq_overlap (hF : 0 < F) (hF' : F < 1) {x y : 𝓚}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ‖x - y‖ ≤ 1 - F) :
    F ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 := by
  rw [norm_sub_rev] at he
  have h := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hy, hx] at h
  nlinarith [Complex.re_le_norm ⟪y, x⟫_ℂ, sq_nonneg (1 - ‖⟪y, x⟫_ℂ‖)]

/-- Let the span of four low states satisfy `HasDressedCode`, let `0 < F < 1`, and let `L ≥ 2` be
so large that the two numerical hypotheses on `depthOffset` and `gateLoss` hold. Then
`OptimalCircuits ψ g M F`. -/
theorem optimalCircuits_of_code
    (H : HasDressedCode (linkCode ψ) (2 * κ) (2 * b) (2 * J) (2 * h) g M)
    (hF : 0 < F) (hF' : F < 1) (hL : 2 ≤ L)
    (hd : ∀ d : ℝ, 0 ≤ d → d ≤ depthFraction F * L →
      80 * Real.log (4 / F) * (4 * d + depthOffset (g / 4) M L) < L)
    (hg : gateLoss 2 (g / 4) M (testRadius (g / 4) M) L < F) :
    OptimalCircuits ψ g M F := by
  intro s hs hs' χ hχ hn
  unfold squareThreshold encodingDiameter at hs
  have hε : 88 * dressingRadius (g / 4) M (1 - F) L < s := by omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨D, N, U, Ω, hc, hu, hΩ, h1, h2, he⟩ :=
      prepare_band H hχ hn (sub_pos.2 hF') hε hs'
    refine ⟨D, N, U, Ω, hc, hu, hΩ, h1, h2, ?_⟩
    rw [stateInner_eq_inner]
    exact sq_overlap hF hF' (link_norm hn) (output_norm hc.spreads hΩ) he
  · intro D U Ω hc hΩ he
    exact lt_of_not_ge fun h' ↦ (hd _ (by positivity) h').not_ge
      (hc.depth_bound H.toHasUniformCodeBounds hL hΩ hχ hn hF he)
  · intro D N U Ω hu hΩ he
    by_contra! h'
    refine hg.not_ge (he.trans (hu.fidelity H (by omega) hΩ hχ hn le_rfl ?_))
    rw [show 72 * N * s ^ 2 = N * (8 * (3 * s) ^ 2) by ring] at h'
    refine le_trans ?_ h'
    gcongr
    omega

end LGT.Z2

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.PreparationScales

/-!
# The cost of preparing low states in a rectangle of fields

Consider the toric code in two fields, `κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`,
`b, J > 0`, on the `L × L` torus. Let `l` be the number for which the `ℤ₂` gauge theory has
topological order if and only if `κ < l b / 2`. For every `κ₀ < l b / 2` there is `h₀ > 0` such
that for all `|κ| ≤ κ₀`, `|h| ≤ h₀`, every `0 < F < 1` and all large `L` there are four low states
for which the preparation of any superposition with squared overlap `F` from a product state, by
layers of commuting gates on squares of side `s`, requires and allows depth of the order `L/s` and
a number of gates of the order `(L/s)²` (`LGT.Z2.OptimalCircuits`). This holds for all `s` between
a threshold of order at most `log L · log log L` and `L`. The same constants apply at the
couplings `(h, J, b, κ)`.

## Main results

* `LGT.Z2.exists_optimalCircuits`.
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

private theorem cost_cutoff (hg : 0 < g) (hM : 0 ≤ M) {F : ℝ} (hF : 0 < F) (hF' : F < 1) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      2 * squareThreshold g M F L ≤ L ∧
      ∀ (κ b J h C c : ℝ), HasToricCode L κ b J h C c g M →
        ∀ ψ, IsLowStates L κ b J h C c g ψ → OptimalCircuits ψ g M F := by
  let r := testRadius (g / 4) M
  let B := adaptiveBuffer (crossingPrefactor 2) (gateRate (g / 4) M r) (F / 2)
  obtain ⟨D, hd⟩ := depth_cutoff hg hM F
  obtain ⟨E, he⟩ := encodingDiameter_sublinear (by positivity : 0 < g / 4) hM
    (sub_pos.2 hF') 0 (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨max (max B D) (max E 4), fun L _ hL ↦ ⟨?_, ?_⟩⟩
  · have h := he L (by omega) (1 - F) (by simp)
    unfold squareThreshold
    have : (4 : ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
    exact_mod_cast (show (2 : ℝ) * (2 * encodingDiameter (g / 4) M (1 - F) L + 1) ≤ L by
      linarith)
  · intro κ b J h C c H ψ hψ
    refine optimalCircuits_of_code (H.2 ψ hψ) hF hF' (by omega) (hd L (by omega)) ?_
    exact lt_of_le_of_lt (adaptiveBuffer_spec (crossingPrefactor_pos (by decide : 0 < 2))
      (gateRate_pos (g / 4) M r) (half_pos hF) (show B ≤ L by omega)) (half_lt_self hF)

/-- **The cost of preparing low states.** Let `l` be the critical value of the `ℤ₂` gauge theory
and `κ₀ < l b / 2`, `b, J > 0`. There are `h₀ > 0` and constants such that for every `0 < F < 1`,
all large `L` and all `|κ| ≤ κ₀`, `|h| ≤ h₀` there are four low states with the property
`OptimalCircuits ψ g M F`, at the couplings `(κ, b, J, h)` and at `(h, J, b, κ)`. The threshold
for the side of the gates is at most `L/2`; see `encodingDiameter_poly` for its growth. -/
theorem exists_optimalCircuits : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J κ₀ : ℝ}, 0 < b → 0 < J → κ₀ < l * b / 2 →
      ∃ h₀ C c g M : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧ 0 ≤ M ∧
        ∀ F : ℝ, 0 < F → F < 1 → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
          2 * squareThreshold g M F L ≤ L ∧ ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ →
            (∃ ψ, IsLowStates L κ b J h C c g ψ ∧ OptimalCircuits ψ g M F) ∧
            (∃ ψ, IsLowStates L h J b κ C c g ψ ∧ OptimalCircuits ψ g M F) := by
  obtain ⟨l, hl, hc, H⟩ := exists_codeRectangle
  refine ⟨l, hl, hc, fun {b J κ₀} hb hJ hκ ↦ ?_⟩
  obtain ⟨h₀, C, c, g, M, hh₀, hC, hc, hg, hM, L₀, h0⟩ := H hb hJ hκ
  refine ⟨h₀, C, c, g, M, hh₀, hC, hc, hg, hM, fun F hF hF' ↦ ?_⟩
  obtain ⟨L₁, h1⟩ := cost_cutoff hg hM hF hF'
  refine ⟨max L₀ L₁, fun L _ hL ↦ ?_⟩
  obtain ⟨hw, hu⟩ := h1 L (by omega)
  refine ⟨hw, fun κ h hκ hh ↦ ?_⟩
  obtain ⟨ha, hb⟩ := (h0 L (by omega)).2 κ h hκ hh
  obtain ⟨ψ, hψ⟩ := ha.1
  obtain ⟨φ, hφ⟩ := hb.1
  exact ⟨⟨ψ, hψ, hu _ _ _ _ _ _ ha _ hψ⟩, ⟨φ, hφ, hu _ _ _ _ _ _ hb _ hφ⟩⟩

end LGT.Z2

end

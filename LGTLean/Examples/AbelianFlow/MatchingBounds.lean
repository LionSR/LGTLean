/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DepthCutoff
import LGTLean.Examples.AbelianFlow.OptimalPreparation

/-!
# Matching bounds for preparing the low band

One volume cutoff works for every error tolerance below the given
ceiling, every superposition, all fields with the same bounds, and
all gate diameters in the interval. The slope of the depth obstruction
is independent of the gap and interaction strength. These parameters
enter only the diameter and volume thresholds.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality QuantumDouble.TreeRegisters FourierTree
open QuantumCircuit.UnitaryCircuit

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M ε e : ℝ} {r t d n : ℕ}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)
local notation "𝓘" => EuclideanSpace ℂ (RegionConfig (fun _ : TorusLink L L ↦ G) (controls L))

/-- The width overhead for simulating the flow and testing a local crossing. -/
def encodingDiameter (s M ε : ℝ) (L : ℕ) : ℕ :=
  min L (max (1 + testRadius s M) (44 * dressingRadius s M ε L))

/-- Depth Θ(L/t), gate count Θ((L/t)²). The upper bounds concern the
same circuit. For the converse neither restriction is imposed in advance. -/
def MatchesPreparation (W : Submodule ℂ 𝓚) (s M θ E : ℝ) : Prop :=
  ∀ (x : 𝓚), x ∈ W → ‖x‖ = 1 → ∀ ε : ℝ, 0 < ε → ε ≤ E →
    ∀ t : ℕ, encodingDiameter s M ε L ≤ t → t ≤ L →
      (∃ d n, PreparedWithin x t d n ε ∧ d * t ≤ 34 * L ∧ n * t ^ 2 ≤ 212 * L ^ 2) ∧
      ∀ d n, PreparedWithin x t d n ε → θ * L < d * (t : ℝ) ∧ L ^ 2 < 32 * n * t ^ 2

omit [CommGroup G] in
theorem PreparedWithin.mono_error {x : 𝓚} (h : PreparedWithin x t d n ε)
    (he : ε ≤ e) : PreparedWithin x t d n e := by
  obtain ⟨c, hd, hn, p, hy, h1⟩ := h
  exact ⟨c, hd, hn, p, hy, h1.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

/-- **Optimal scaling throughout a gapped rectangle.** The hypotheses on
the band are supplied by `exists_twoFieldCodes` for arbitrary finite
abelian groups and by `exists_codeRectangle` in the signed binary case. -/
theorem exists_matching_bounds (G : Type) [CommGroup G] [Nontrivial G]
    [Fintype G] [DecidableEq G] (hg : 0 < g) (hM : 0 ≤ M) {θ : ℝ} (he : e ^ 2 < 2)
    (hθ : 160 * Real.log ((Fintype.card G : ℝ) ^ 2 / (1 - e ^ 2 / 2) ^ 2) * θ < 1) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))) (a b J h : ℝ),
        HasDressedCode W a b J h g M → MatchesPreparation W (g / 4) M θ e := by
  let r := testRadius (g / 4) M
  let q := Fintype.card G
  let B := purityBudget q (g / 4) M r ((1 - e ^ 2 / 2) ^ 2)
  let A := 80 * Real.log ((Fintype.card G : ℝ) ^ 2 / (1 - e ^ 2 / 2) ^ 2)
  have hA : A * (2 * θ) < 1 := by unfold A; linarith
  obtain ⟨L₀, h0⟩ := exists_depth_cutoff (by positivity : 0 < g / 4) hM hA
  refine ⟨max (max L₀ B) (2 + r), fun L _ hL W a b J h H x hx hx' ε hε hε' t ht ht' ↦ ?_⟩
  have hl : 1 + r ≤ L := by omega
  unfold encodingDiameter at ht
  refine ⟨H.preparation_upper hx hε
    ((min_le_min le_rfl (le_max_right _ _)).trans ht) ht', fun d n hp ↦ ?_⟩
  have hp' := hp.mono_error hε'
  refine ⟨?_, hp'.gates_lower H hx hx' he
    (le_trans (le_min hl (le_max_left _ _)) ht) (by change B ≤ L; omega)⟩
  by_contra! hsmall
  exact (h0 L (by omega) (2 * d * (t : ℝ)) (by positivity) (by linarith)).not_ge
    (hp'.depth_lower H.toHasUniformCodeBounds hx hx' (by omega) he)

end LGT.AbelianFields

end

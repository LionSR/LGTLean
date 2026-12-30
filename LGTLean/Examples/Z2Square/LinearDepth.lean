/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DepthCutoff
import LGTLean.Examples.Z2Square.LightCone

/-!
# Linear preparation depth at arbitrary fixed fidelity

This strengthens `exists_lowStates_not_circuit` of `LongRangeEntanglement`. We use
the same commuting-layer circuits, product inputs and low states. A finite-size estimate
on the squared overlap decays almost exponentially for bounded depth. For every fixed
positive target fidelity the gate side times the depth must grow at least linearly in
`L`, uniformly over the signed two-field rectangle and the superposition in the band.
-/

open Matrix ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

variable {s D R : ℕ} {ε : ℝ}

theorem mem_linkCode {ψ : Fin 4 → 𝓗} {χ : 𝓗}
    (hχ : χ ∈ Submodule.span ℂ (Set.range ψ)) : WithLp.toLp 2 (linkFun χ) ∈ linkCode ψ := by
  let F := (linkEquiv L).trans (WithLp.linearEquiv 2 ℂ (𝒞 → ℂ)).symm
  have h := Submodule.mem_map_of_mem (f := F.toLinearMap) hχ
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

theorem link_norm {χ : 𝓗} (hχ : ∑ u, ‖linkFun χ u‖ ^ 2 = 1) :
    ‖(WithLp.toLp 2 (linkFun χ) : EuclideanSpace ℂ 𝒞)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  exact hχ

theorem output_norm {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : Spreads U R) {Ω : 𝓗}
    (hΩ : IsProductState Ω) :
    ‖(WithLp.toLp 2 (linkFun (U Ω)) : EuclideanSpace ℂ 𝒞)‖ = 1 := by
  have he := hU.1 Ω Ω
  simp only [stateInner_eq_inner, inner_self_eq_norm_sq_to_K, hΩ.norm] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by exact_mod_cast he)

/-- **Finite-volume fidelity obstruction for every bounded light cone.** -/
theorem Spreads.fidelity {ψ : Fin 4 → 𝓗} (hc : HasUniformCodeBounds (linkCode ψ) g M)
    (hL : 2 ≤ L) {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : Spreads U R) {Ω : 𝓗} (hΩ : IsProductState Ω)
    {χ : 𝓗} (hχ : χ ∈ Submodule.span ℂ (Set.range ψ)) (hn : ∑ u, ‖linkFun χ u‖ ^ 2 = 1) :
    ‖stateInner L (U Ω) χ‖ ^ 2 ≤ 4 *
      Real.exp (-(L / (80 * (4 * (R : ℝ) + depthOffset (g / 4) M L)))) := by
  rw [stateInner_eq_inner]
  have h1 := hc.fidelity hL (output_norm hU hΩ) (mem_linkCode hχ) (link_norm hn)
    (hU.clustersAt hΩ)
  norm_num [show Fintype.card ℤˣ = 2 from rfl] at h1
  exact h1

/-- **Necessary depth at any target fidelity** for the original circuit definition. -/
theorem IsCircuit.depth_bound {ψ : Fin 4 → 𝓗} (hc : HasUniformCodeBounds (linkCode ψ) g M)
    (hL : 2 ≤ L) {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : IsCircuit s D U) {Ω : 𝓗} (hΩ : IsProductState Ω)
    {χ : 𝓗} (hχ : χ ∈ Submodule.span ℂ (Set.range ψ)) (hn : ∑ u, ‖linkFun χ u‖ ^ 2 = 1)
    (hε : 0 < ε) (he : ε ≤ ‖stateInner L (U Ω) χ‖ ^ 2) :
    (L : ℝ) ≤ 80 * Real.log (4 / ε) *
      (4 * ((D : ℝ) * s) + depthOffset (g / 4) M L) := by
  rw [stateInner_eq_inner] at he
  have h1 := hc.correlation_length hL (output_norm hU.spreads hΩ) (mem_linkCode hχ)
    (link_norm hn) (hU.spreads.clustersAt hΩ) hε he
  norm_num [show Fintype.card ℤˣ = 2 from rfl] at h1
  exact h1

/-- A fixed fraction of the side, independent of the first and second fields. -/
def depthFraction (ε : ℝ) : ℝ := 1 / (16 * (1 + |80 * Real.log (4 / ε)|))

theorem depthFraction_pos (ε : ℝ) : 0 < depthFraction ε := by
  unfold depthFraction
  positivity

theorem depth_cutoff (hg : 0 < g) (hM : 0 ≤ M) (ε : ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ d : ℝ, 0 ≤ d → d ≤ depthFraction ε * L →
      80 * Real.log (4 / ε) * (4 * d + depthOffset (g / 4) M L) < L := by
  have h : 80 * Real.log (4 / ε) * (4 * depthFraction ε) < 1 := by
    unfold depthFraction
    field_simp
    linarith [le_abs_self (80 * Real.log (4 / ε)), abs_nonneg (80 * Real.log (4 / ε))]
  obtain ⟨L₀, h0⟩ := exists_depth_cutoff (by positivity : 0 < g / 4) hM h
  exact ⟨L₀, fun L hL d hd hd' ↦ h0 L hL _ (by positivity) (by linarith)⟩

/-- **Linear depth at fixed fidelity.** For all large enough sizes, all circuits below
the stated fraction have squared overlap strictly below `ε` with every normalized vector
in the low band. The size cutoff is independent of both fields, depth and gate side. -/
theorem exists_linearDepth : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J κ₀ : ℝ}, 0 < b → 0 < J → κ₀ < l * b / 2 →
      ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
        ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
          ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ →
            ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
              IsLowStates L κ b J h C c g ψ ∧
              ∀ s D : ℕ, (D : ℝ) * s ≤ depthFraction ε * L →
                ∀ U Ω, IsCircuit s D U → IsProductState Ω →
                  ∀ χ ∈ Submodule.span ℂ (Set.range ψ), ∑ u, ‖linkFun χ u‖ ^ 2 = 1 →
                    ‖stateInner L (U Ω) χ‖ ^ 2 < ε := by
  obtain ⟨l, hl, hcrit, H⟩ := exists_codeRectangle
  refine ⟨l, hl, hcrit, fun {b J κ₀} hb hJ hκ₀ ↦ ?_⟩
  obtain ⟨h₀, C, c, g, M, hh₀, hC, hc, hg, hM, L₀, h0⟩ := H hb hJ hκ₀
  refine ⟨h₀, C, c, g, hh₀, hC, hc, hg, fun ε hε ↦ ?_⟩
  obtain ⟨L₁, h1⟩ := depth_cutoff hg hM ε
  refine ⟨max 2 (max L₀ L₁), fun L _ hL κ h hκ hh ↦ ?_⟩
  obtain ⟨ψ, hψ, hcode⟩ := ((h0 L (by omega)).2 κ h hκ hh).1.states
  refine ⟨ψ, hψ, fun s D hD U Ω hU hΩ χ hχ hn ↦ lt_of_not_ge fun he ↦ ?_⟩
  exact (h1 L (by omega) _ (by positivity) hD).not_ge
    (hU.depth_bound hcode (by omega) hΩ hχ hn hε he)

end LGT.Z2

end

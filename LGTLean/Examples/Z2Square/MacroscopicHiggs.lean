/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.HiggsLocalOrder
import LGTLean.Examples.Z2Square.CodeSquares

/-!
# Macroscopic local order with dynamical charges

Lift the toric-code band into the physical space of the gauge theory with matter.
Fixing the unitary gauge enlarges a square by one lattice step. The spectral gap,
splitting, norm bound and almost exponential compression error are unchanged.
-/

open SpectralFilter

noncomputable section

namespace LGT.Z2

open GroupElement AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓚" => HiggsSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

variable (L) in
/-- Four gauge-invariant eigenstates with macroscopic order for matter and links. The
operator being tested need not preserve the physical subspace. -/
def HasHiggsCodeLevels (κ b J h C c g M : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (E : Fin 4 → ℝ), (∀ i, |E i - E₀| ≤ C * Real.exp (-(c * L))) ∧
    ∃ Ψ : Fin 4 → 𝓚, (∀ i j, higgsInner L (Ψ i) (Ψ j) = if i = j then 1 else 0) ∧
      (∀ i, Ψ i ∈ higgsPhysical L ∧ higgsHamiltonian L κ b J h (Ψ i) = (E i : ℂ) • Ψ i) ∧
      (∀ Φ ∈ higgsPhysical L, Φ ≠ 0 → ∀ μ : ℂ, higgsHamiltonian L κ b J h Φ = μ • Φ →
        ∃ x : ℝ, μ = x ∧ (Φ ∈ Submodule.span ℂ (Set.range Ψ) ∨ E₀ + g ≤ x)) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → 8 ≤ η * L → ∀ r : ℕ, (r : ℝ) + 1 + η * L ≤ L →
        ∀ v : 𝒱, ∀ O ∈ higgsSquareAlgebra v r, ∀ B : ℝ, 0 ≤ B → HasHiggsNormLE O B →
          ∃ z : ℂ, ∀ i j, ‖higgsInner L (Ψ i) (O (Ψ j)) - if i = j then z else 0‖ ≤
            B * (regionCost (g / 4) M η * Real.exp (-(regionRate (g / 4) M η * nearLinear L)))

theorem HasToricCode.higgs (H : HasToricCode L κ b J h C c g M) :
    HasHiggsCodeLevels L κ b J h C c g M := by
  obtain ⟨ψ, hψ, hcode⟩ := H.states
  obtain ⟨E₀, E, hE, Ψ, ho, he, hg, hi⟩ := hψ.higgs
  refine ⟨E₀, E, hE, Ψ, ho, he, hg, fun η hη hη' hL r hr v O hO B hB hn ↦ ?_⟩
  obtain ⟨z, hz⟩ := hψ.macroscopic hcode hη hη' hL (r := r + 1) (by simpa)
    (restrictOperator_mem hO) hB (hasNormLE_restrictOperator hn)
  exact ⟨z, fun i j ↦ by rw [hi]; exact hz i j⟩

/-- **Uniform macroscopic Higgs order along both axes**, with either sign of the fields.
This uses the critical value at zero second field. The size of the interval transverse
to the axis is existential. -/
theorem exists_higgsMacroscopicOrder : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J κ₀ : ℝ}, 0 < b → 0 < J → κ₀ < l * b / 2 →
      ∃ h₀ C c g M : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧ 0 ≤ M ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 * (C * Real.exp (-(c * L))) ≤ g ∧
          ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ →
            HasHiggsCodeLevels L κ b J h C c g M ∧ HasHiggsCodeLevels L h J b κ C c g M := by
  obtain ⟨l, hl, hcrit, H⟩ := exists_codeRectangle
  refine ⟨l, hl, hcrit, fun {b J κ₀} hb hJ hκ₀ ↦ ?_⟩
  obtain ⟨h₀, C, c, g, M, hh₀, hC, hc, hg, hM, L₀, h0⟩ := H hb hJ hκ₀
  refine ⟨h₀, C, c, g, M, hh₀, hC, hc, hg, hM, L₀, fun L _ hL ↦
    ⟨(h0 L hL).1, fun κ h hκ hh ↦ ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h0 L hL).2 κ h hκ hh
  exact ⟨h1.higgs, h2.higgs⟩

end LGT.Z2

end

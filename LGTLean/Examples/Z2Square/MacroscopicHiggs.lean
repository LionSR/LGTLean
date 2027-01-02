/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.HiggsLocalOrder
import LGTLean.Examples.Z2Square.CodeSquares

/-!
# The gauge theory with charges on squares of side at most `(1 - η) L - 1`

Consider the `ℤ₂` gauge theory with Higgs matter on the `L × L` torus,
`κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v σ^x_v - h Σ_e σ^z_{src e} Z_e σ^z_{dst e}`, on its
gauge-invariant states. In the unitary gauge it is the toric code in two fields, and an operator
on the matter and the links of a square of side `r` becomes an operator on the links of a square
of side `r + 1`. From the estimates `LGT.Z2.HasToricCode` we obtain four orthonormal
gauge-invariant eigenstates with energies within `C e^{-cL}`, a gap `g` above them, and for
`0 < η ≤ 1`, `8 ≤ ηL` and `r + 1 + ηL ≤ L` the estimate

`|⟨Ψ_i, O Ψ_j⟩ - z δ_{ij}| ≤ B A(η) exp (-a(η) L / (1 + log (1 + L)))`

for operators `O` of norm at most `B` on a square of side `r`, which need not be gauge invariant.
This holds in a rectangle of fields around each axis, below the critical value of the pure gauge
theory.

## Main definitions

* `LGT.Z2.HasHiggsCodeLevels`: the four states with the estimate.

## Main results

* `LGT.Z2.HasToricCode.higgs`, `LGT.Z2.exists_higgsMacroscopicOrder`.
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
/-- There are four orthonormal gauge-invariant eigenstates with energies within `C e^{-cL}` of
`E₀`, all gauge-invariant eigenvectors outside of their span have energy at least `E₀ + g`, and
for `0 < η ≤ 1`, `8 ≤ ηL`, `r + 1 + ηL ≤ L` every operator of norm at most `B` on the matter and
the links of a square of side `r` is a multiple of the identity between them up to
`B · regionCost (g/4) M η · exp (-regionRate (g/4) M η · nearLinear L)`. -/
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

/-- The estimates `HasToricCode` for the toric code in two fields imply `HasHiggsCodeLevels` for
the gauge theory with charges at the same couplings. -/
theorem HasToricCode.higgs (H : HasToricCode L κ b J h C c g M) :
    HasHiggsCodeLevels L κ b J h C c g M := by
  obtain ⟨ψ, hψ, hcode⟩ := H.states
  obtain ⟨E₀, E, hE, Ψ, ho, he, hg, hi⟩ := hψ.higgs
  refine ⟨E₀, E, hE, Ψ, ho, he, hg, fun η hη hη' hL r hr v O hO B hB hn ↦ ?_⟩
  obtain ⟨z, hz⟩ := hψ.macroscopic hcode hη hη' hL (r := r + 1) (by simpa)
    (restrictOperator_mem hO) hB (hasNormLE_restrictOperator hn)
  exact ⟨z, fun i j ↦ by rw [hi]; exact hz i j⟩

/-- Let `l` be the critical value of the pure `ℤ₂` gauge theory and `κ₀ < l b / 2`, `b, J > 0`.
There are `h₀ > 0` and constants such that for all large `L` and all real `κ, h` with `|κ| ≤ κ₀`,
`|h| ≤ h₀` the property `HasHiggsCodeLevels` holds at `(κ, b, J, h)` and at the exchanged
couplings `(h, J, b, κ)`. No value of `h₀` is given. -/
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

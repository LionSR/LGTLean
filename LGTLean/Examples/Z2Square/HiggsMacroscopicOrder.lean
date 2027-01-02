/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.HiggsLocalOrder
import LGTLean.Examples.Z2Square.MacroscopicOrder

/-!
# Macroscopic local order with dynamical charges

In the unitary gauge a measurement on the matter and links of a square
becomes a measurement on a square one spacing larger. Thus a bound on
all fixed fractions of the torus side transports to the physical sector
with the same range of fractions. The original measurement need not
preserve that sector.
-/

open Finset ManyBody

noncomputable section

namespace LGT.Z2

open GroupElement Ising

/-- Four physical low states and exponentially small matrix element
errors for all measurements in squares of side at most `(1 - 1/k) L`. -/
def HasHiggsSquareBand (L : ℕ) [NeZero L] (κ b J h g : ℝ) (c : ℕ → ℝ)
    (size : ℕ → ℕ) : Prop :=
  ∃ (E₀ : ℝ) (E : Fin 4 → ℝ), (∀ i, |E i - E₀| ≤ Real.exp (-(g * L))) ∧
    ∃ ψ : Fin 4 → HiggsSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
      (∀ i j, higgsInner L (ψ i) (ψ j) = if i = j then 1 else 0) ∧
      (∀ i, ψ i ∈ higgsPhysical L ∧ higgsHamiltonian L κ b J h (ψ i) = (E i : ℂ) • ψ i) ∧
      (∀ φ ∈ higgsPhysical L, φ ≠ 0 → ∀ μ : ℂ, higgsHamiltonian L κ b J h φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (Set.range ψ) ∨ E₀ + g ≤ x)) ∧
      ∀ k, size k ≤ L → ∀ r, L ≤ k * (L - r) → ∀ v : ZMod L × ZMod L,
        ∀ O ∈ higgsSquareAlgebra v r, ∀ B : ℝ, 0 ≤ B → HasHiggsNormLE O B →
          ∃ z : ℂ, ∀ i j, ‖higgsInner L (ψ i) (O (ψ j)) - if i = j then z else 0‖ ≤
            B * (4 * Real.exp (-(c k * L)))

/-- The gap and the four levels pass unchanged to the physical space.
For the local estimate it suffices to halve the relative margin. -/
theorem HasSquareBand.higgs {L : ℕ} [NeZero L] {κ b J h g : ℝ}
    {c : ℕ → ℝ} {size : ℕ → ℕ} (H : HasSquareBand L κ b J h g c size 0) :
    HasHiggsSquareBand L κ b J h g (fun k ↦ c (2 * k))
      (fun k ↦ max (size (2 * k)) (2 * k)) := by
  obtain ⟨ψ, hψ, htest⟩ := H
  obtain ⟨E₀, E, hE, Φ, h1, h2, h3, hinner⟩ := hψ.higgs
  refine ⟨E₀, E, by simpa only [one_mul] using hE, Φ, h1, h2, h3, ?_⟩
  intro k hk r hr v O hO B hB hn
  have hd : 2 * k * 1 ≤ L := by simpa only [mul_one] using le_of_max_le_right hk
  obtain ⟨z, hz⟩ := htest (2 * k) (le_of_max_le_left hk) (r + 1) (margin (r := r) (d := 1) hr hd)
    _ _ (restrictOperator_mem hO) B hB (hasNormLE_restrictOperator hn)
  exact ⟨z, fun i j ↦ by rw [hinner]; exact hz i j⟩

/-- Around each ordered axis of the two-dimensional `ℤ₂` Higgs model
there is a rectangle where the four low states remain indistinguishable
on squares of any fixed fraction of the period strictly below one.
The spectral estimates are restricted to gauge-invariant states. -/
theorem exists_higgsMacroscopicLocalOrder : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ h₀ > 0, ∃ g > 0, ∃ L₀ : ℕ,
        ∃ (c : ℕ → ℝ) (size : ℕ → ℕ), (∀ k, 0 < c k) ∧
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ κ h : ℝ, |κ| ≤ a → |h| ≤ h₀ →
            HasHiggsSquareBand L κ (2 * |β|) J h g c size ∧
            HasHiggsSquareBand L h J (2 * |β|) κ g c size) := by
  obtain ⟨l, hl, H⟩ := exists_macroscopicLocalOrder_axes
  refine ⟨l, hl, fun ha hβ ↦ ⟨(H ha hβ).1, fun hlt J hJ ↦ ?_⟩⟩
  obtain ⟨h₀, hh₀, g, hg, L₀, c, size, hc, hband⟩ := (H ha hβ).2 hlt J hJ
  refine ⟨h₀, hh₀, g, hg, L₀, fun k ↦ c (2 * k), fun k ↦ max (size (2 * k)) (2 * k),
    fun k ↦ hc _, fun L _ hL κ h hκ hh ↦ ?_⟩
  obtain ⟨B, B'⟩ := hband L hL κ h hκ hh
  exact ⟨B.higgs, B'.higgs⟩

end LGT.Z2

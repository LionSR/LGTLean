/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.HiggsLocalOrder
import LGTLean.Examples.Z2Square.MacroscopicOrder

/-!
# Local indistinguishability on macroscopic squares in the gauge theory with charges

Consider the `ℤ₂` gauge theory with Higgs matter on the `L × L` torus,
`κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v σ^x_v - h Σ_e σ^z_{src e} Z_e σ^z_{dst e}`, on its
gauge-invariant states (`LGT.Z2.higgsHamiltonian`). In the unitary gauge it is the toric code in
two fields on the states of the links, and an operator on the matter and the links of a square of
side `r` has the same matrix elements between gauge-invariant states as an operator on the links
of a square of side `r + 1`.

Therefore the estimates of `LGTLean/Examples/Z2Square/MacroscopicOrder.lean` hold for this theory.
Near each axis of the phase with topological order there is a rectangle of fields in which there
are four gauge-invariant eigenstates with energies within `e^{-gL}` of a number `E₀`, all other
gauge-invariant energies are at least `E₀ + g`, and for every `k` and all `L` larger than a number
depending on `k` every operator of norm at most `B`
on a square of side `r ≤ (1 - 1/k) L` is a multiple of the identity between them up to
`4 B e^{-c_k L}`. The operator need not be gauge invariant.

## Main definitions

* `LGT.Z2.HasHiggsSquareBand`: the property above.

## Main results

* `LGT.Z2.HasSquareBand.higgs`, `LGT.Z2.exists_higgsMacroscopicLocalOrder`.
-/

open Finset ManyBody

noncomputable section

namespace LGT.Z2

open GroupElement Ising

/-- There are four orthonormal gauge-invariant eigenstates with energies within `e^{-gL}` of a
number `E₀`, all gauge-invariant eigenvectors outside of their span have energy at least `E₀ + g`,
and for every `k` with `size k ≤ L` every operator of norm at most `B` on the matter and the links
of a square of side `r`, `L ≤ k (L - r)`, is a multiple of the identity between them up to
`4 B e^{-c_k L}`. -/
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

/-- The property `HasSquareBand` of the toric code in two fields implies `HasHiggsSquareBand` at
the same couplings, with the rates `c_{2k}` and larger thresholds for `L`. -/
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

/-- Let `l` be the critical value of the pure `ℤ₂` gauge theory and `0 < a < l |β|`, `J > 0`.
There are `h₀, g > 0` and rates `c_k > 0` such that for all large `L` and `|κ| ≤ a`, `|h| ≤ h₀`
the property `HasHiggsSquareBand` holds at the couplings `(κ, 2|β|, J, h)` and at
`(h, J, 2|β|, κ)`, with the same constants. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDStrongCoupling
import LGTLean.States.GroundStatePEPS.PolynomialPEPS

/-!
# The ground states of `ℤ_N` and of truncated `U(1)` gauge theory as PEPS

The Kogut–Susskind Hamiltonians of pure gauge theory in 2+1 dimensions on the open square
`{0, …, L - 1}²`, in the flux basis, with the coupling `g`:

* for `ℤ_N`, `N ≥ 2`, the operator `LGT.ZNLimit.hopDataZN`, with the electric energy
  `λ Σ_e (1 - cos(2π l_e / N))`, `λ = g² N² / (4 π²)`, and the plaquette terms
  `-(P + P†)/(2 g²)`;
* for `U(1)`, the operator `LGT.CompactQED.hopData`, with the electric energy `(g²/2) Σ_e l_e²` and
  the same plaquette terms, restricted to the fluxes `|l_e| ≤ M`: the matrix of the Hamiltonian
  between the configurations with these fluxes.

**Theorem** (`LGT.ZNLimit.exists_isLinkPEPS`, `LGT.CompactQED.exists_isLinkPEPS`). For
`g⁴ > 12 π² e` in the first case and `g⁴ > 48 e` in the second there are constants `C` and `κ` such
that for every `L ≥ 2`

* the ground state `Ω` is unique, with a gap of at least `2 g²/π² - 4 e/g²` or `g²/2 - 4 e/g²`;
* there is a normalized projected entangled pair state `Ψ` of bond dimension at most `C L^κ` with
  `‖Ψ - Ω‖ ≤ 2/L` that satisfies Gauss' law without charges exactly.

Nothing is assumed: the gap is part of the statement. The constants depend on `g` and on `N` or `M`,
not on `L`. The theorems are the library's own; the input on projected entangled pair states is
described in `LGTLean/States/GroundStatePEPS/PolynomialPEPS.lean`.

Sources of the Hamiltonians: arXiv:1503.02312, `eq:abKS` (line 726), and the `ℤ_N` theory
of `LGTLean/Models/PureFlux/ZNLimit.lean`.
-/

open Finset ManyBody Matrix Real

noncomputable section

namespace LGT

open FluxTail GroundStatePEPS

namespace CompactQED

instance (M : ℕ) : Fact ((0 : ℤ) ∈ Icc (-(M : ℤ)) M) :=
  ⟨mem_Icc.2 ⟨neg_nonpos.2 (Int.natCast_nonneg M), Int.natCast_nonneg M⟩⟩

/-- **The Hamiltonian of compact QED for the fluxes `|l_e| ≤ M`** on the open square. -/
def truncatedHamiltonian (L M : ℕ) (g : ℝ) :
    Matrix (HypercubicOpenLink L 2 → Icc (-(M : ℤ)) M) (HypercubicOpenLink L 2 → Icc (-(M : ℤ)) M)
      ℂ :=
  boxMatrix ⟨lift, lift_injective⟩ (hopData (hypercubicOpen L 2) hypercubicOpenSquare g).diag
    (hoppingPart (hopData (hypercubicOpen L 2) hypercubicOpenSquare g))

theorem truncatedHamiltonian_eq (L M : ℕ) (g : ℝ) : truncatedHamiltonian L M g =
    (registerInteraction (Icc (-(M : ℤ)) M) (fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) ((g ^ 2)⁻¹ / 2)
      (squareShift L 1)).hamiltonian := by
  refine IsFluxSystem.boxMatrix_eq ?_
  convert isFluxSystem (Λ := hypercubicOpen L 2) (plaq := hypercubicOpenSquare) (g := g) using 1
  funext p e
  exact (smul_eq_mul _ _).trans (mul_one _)

/-- **The ground state of truncated compact QED in 2+1 dimensions at strong coupling is a
gauge-invariant projected entangled pair state of polynomial bond dimension**, up to an error `2/L`.
-/
theorem exists_isLinkPEPS {M : ℕ} (hM : 0 < M) {g : ℝ} (hg0 : g ≠ 0)
    (hg : 48 * exp 1 < g ^ 4) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ L : ℕ, 2 ≤ L →
      ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (HypercubicOpenLink L 2 → Icc (-(M : ℤ)) M)), ‖Ω‖ = 1 ∧
        IsGapped (truncatedHamiltonian L M g) E₀ (g ^ 2 / 2 - 4 * exp 1 / g ^ 2) ∧
        groundSpace (truncatedHamiltonian L M g) E₀ = Submodule.span ℂ {Ω} ∧
        ∃ Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → Icc (-(M : ℤ)) M), ‖Ψ‖ = 1 ∧
          ‖Ψ - Ω‖ ≤ 2 / L ∧
          (∀ l, Ψ l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ (l e : ℤ)) v = 0) ∧
            IsLinkPEPS (0 : Icc (-(M : ℤ)) M) (C * (L : ℝ) ^ κ) Ψ := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hnt : Nontrivial (Icc (-(M : ℤ)) M) :=
    ⟨0, ⟨1, mem_Icc.2 ⟨by omega, by omega⟩⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  have hN := isFluxEnergy g
  have h := exists_isLinkPEPS_strongCoupling (R := Icc (-(M : ℤ)) M) (u := (1 : ℤ)) one_ne_zero
    (φ := fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) (c := (g ^ 2)⁻¹ / 2) (Δ := g ^ 2 / 2)
    (by positivity) hN.map_zero (fun b hb ↦ hN.le_of_ne (by positivity) hb) (by positivity) (by
      rw [show 48 * exp 1 * ((g ^ 2)⁻¹ / 2) = 24 * exp 1 / g ^ 2 by ring,
        div_lt_div_iff₀ hg2 two_pos]
      linarith [show g ^ 2 * g ^ 2 = g ^ 4 by ring])
  simp only [← truncatedHamiltonian_eq] at h
  rwa [show g ^ 2 / 2 - 8 * exp 1 * ((g ^ 2)⁻¹ / 2) = g ^ 2 / 2 - 4 * exp 1 / g ^ 2 by
    field_simp
    ring] at h

end CompactQED

namespace ZNLimit

variable {N : ℕ} [NeZero N]

instance : Fact ((0 : ZMod N) ∈ (univ : Finset (ZMod N))) := ⟨mem_univ 0⟩

/-- **The Hamiltonian of `ℤ_N` gauge theory** on the open square, as a matrix. -/
def matrixZN (L N : ℕ) [NeZero N] (g : ℝ) :
    Matrix (HypercubicOpenLink L 2 → (univ : Finset (ZMod N)))
      (HypercubicOpenLink L 2 → (univ : Finset (ZMod N))) ℂ :=
  boxMatrix ⟨lift, lift_injective⟩ (hopDataZN (hypercubicOpen L 2) hypercubicOpenSquare N g).diag
    (hoppingPart (hopDataZN (hypercubicOpen L 2) hypercubicOpenSquare N g))

theorem matrixZN_eq (L : ℕ) (g : ℝ) : matrixZN L N g =
    (registerInteraction (univ : Finset (ZMod N))
      (fun z : ZMod N ↦ coupling N g * (1 - cos (2 * π / N * z.val))) ((g ^ 2)⁻¹ / 2)
      (squareShift L 1)).hamiltonian := by
  refine IsFluxSystem.boxMatrix_eq ?_
  convert isFluxSystem (Λ := hypercubicOpen L 2) (plaq := hypercubicOpenSquare) (g := g) N using 1
  funext p e
  exact zsmul_one _

/-- **The ground state of `ℤ_N` gauge theory in 2+1 dimensions at strong coupling is a
gauge-invariant projected entangled pair state of polynomial bond dimension**, up to an error `2/L`.
-/
theorem exists_isLinkPEPS (hN2 : 2 ≤ N) {g : ℝ} (hg0 : g ≠ 0) (hg : 12 * π ^ 2 * exp 1 < g ^ 4) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ L : ℕ, 2 ≤ L →
      ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (HypercubicOpenLink L 2 → (univ : Finset (ZMod N)))),
        ‖Ω‖ = 1 ∧ IsGapped (matrixZN L N g) E₀ (2 * g ^ 2 / π ^ 2 - 4 * exp 1 / g ^ 2) ∧
        groundSpace (matrixZN L N g) E₀ = Submodule.span ℂ {Ω} ∧
        ∃ Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → (univ : Finset (ZMod N))), ‖Ψ‖ = 1 ∧
          ‖Ψ - Ω‖ ≤ 2 / L ∧
          (∀ l, Ψ l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ (l e : ZMod N)) v = 0) ∧
            IsLinkPEPS (0 : (univ : Finset (ZMod N))) (C * (L : ℝ) ^ κ) Ψ := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hπ : (0 : ℝ) < π ^ 2 := by positivity
  have : Fact (1 < N) := ⟨hN2⟩
  have hnt : Nontrivial (univ : Finset (ZMod N)) :=
    ⟨0, ⟨1, mem_univ 1⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  have hN := isFluxEnergy N g
  have h := exists_isLinkPEPS_strongCoupling (R := (univ : Finset (ZMod N))) (u := (1 : ZMod N))
    one_ne_zero (φ := fun z : ZMod N ↦ coupling N g * (1 - cos (2 * π / N * z.val)))
    (c := (g ^ 2)⁻¹ / 2) (Δ := 2 * g ^ 2 / π ^ 2) (by positivity) hN.map_zero
    (fun b hb ↦ hN.le_of_ne (by positivity) hb) (by positivity) (by
      rw [show 48 * exp 1 * ((g ^ 2)⁻¹ / 2) = 24 * exp 1 / g ^ 2 by ring, div_lt_div_iff₀ hg2 hπ]
      linarith [show 2 * g ^ 2 * g ^ 2 = 2 * g ^ 4 by ring])
  simp only [← matrixZN_eq] at h
  rwa [show 2 * g ^ 2 / π ^ 2 - 8 * exp 1 * ((g ^ 2)⁻¹ / 2) =
      2 * g ^ 2 / π ^ 2 - 4 * exp 1 / g ^ 2 by
    field_simp
    ring] at h

end ZNLimit

end LGT

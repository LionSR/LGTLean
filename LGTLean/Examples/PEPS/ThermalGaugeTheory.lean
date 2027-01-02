/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDThermodynamicLimit
import LGTLean.States.ThermalState.PureGauge

/-!
# Thermal states of `ℤ_N` and of truncated `U(1)` gauge theory as tensor networks

The Kogut–Susskind Hamiltonians of pure gauge theory on the open hypercubic lattice
`{0, …, L - 1}^d`, in the flux basis, with the coupling `g`:

* for `ℤ_N` the operator `LGT.ZNLimit.hopDataZN`, with the electric energy
  `λ Σ_e (1 - cos(2π l_e / N))`, `λ = g² N² / (4 π²)`, and the plaquette terms `-(P + P†)/(2 g²)`;
* for `U(1)` the operator `LGT.CompactQED.hopData`, with the electric energy `(g²/2) Σ_e l_e²` and
  the same plaquette terms, restricted to the fluxes `|l_e| ≤ M`: the matrix of the Hamiltonian
  between the configurations with these fluxes.

For `d = 2` these are the matrices `LGT.ZNLimit.matrixZN` and `LGT.CompactQED.truncatedHamiltonian`
of `LGTLean/Examples/PEPS/GaugeTheoryGroundStates.lean`, whose ground states are treated there at
strong coupling.

**Theorem** (`LGT.ZNLimit.exists_isNetworkOperator_thermalState`,
`LGT.CompactQED.exists_isNetworkOperator_thermalState`). For every coupling `g` there is a constant
`C` such that for every `L ≥ 1`, all static charges `q` that occur, every inverse temperature
`β ≥ 0` and every `0 < ε ≤ 1` the thermal state `P e^{-βH} / Tr (P e^{-βH})` of the states with the
static charges `q` is within `ε` in trace norm of a density matrix on the same states which is a
tensor network on the lattice of bond dimension at most `(C (1 + β) L^d / ε) ^ (C (1 + β))`: a
matrix product operator for `d = 1`, a projected entangled pair operator for `d = 2`.

The weak coupling and low temperature regimes are included, and no gap is assumed; the constant
depends on `g`, on `d` and on `N` or `M`. The theorems are the library's own, see
`LGTLean/States/ThermalState/PureGauge.lean`. Sources of the Hamiltonians: arXiv:1503.02312,
`eq:abKS` (line 726), and the `ℤ_N` theory of `LGTLean/Models/PureFlux/ZNLimit.lean`.
-/

open Finset ManyBody Matrix Real TNLean.Network
open scoped ComplexOrder

noncomputable section

namespace LGT

open FluxTail ThermalState

namespace ThermalState

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {R : Finset G}

/-- **The general form.** The Hamiltonians `𝓗 L` on the open hypercubic lattices have the energies
`φ` of the fluxes and the plaquette terms with the coefficient `c` and the flux `u`; the thermal
states are those of their matrices between the configurations with fluxes in `R`. -/
theorem exists_isNetworkOperator_of_isFluxSystem (d : ℕ) [Fact ((0 : G) ∈ R)] {φ : G → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (u : G)
    {𝓗 : ∀ L, HopData (HypercubicOpenLink L d → G) (HypercubicOpenSquare L d)}
    (h𝓗 : ∀ L, IsFluxSystem (𝓗 L) φ c fun p e ↦ (hypercubicOpenSquare p).2.flow e • u) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∀ q : (Fin d → Fin L) → G,
      (∃ l : HypercubicOpenLink L d → R, HasStaticCharge (hypercubicOpen L d) q l) →
      ∀ β : ℝ, 0 ≤ β → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ρ : Matrix (HypercubicOpenLink L d → R) (HypercubicOpenLink L d → R) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        staticChargeProjection (hypercubicOpen L d) q R * ρ = ρ ∧
        ρ * staticChargeProjection (hypercubicOpen L d) q R = ρ ∧
        traceNorm (ρ - projectedGibbsState
          (staticChargeProjection (hypercubicOpen L d) q R)
          (boxMatrix ⟨lift, lift_injective⟩ (𝓗 L).diag (hoppingPart (𝓗 L))) β) ≤ ε ∧
        IsNetworkOperator (X := fun _ : HypercubicOpenLink L d ↦ R) (hypercubicOpen L d).src
          (hypercubicOpen L d).dst (hypercubicOpen L d).src
          ((C * (1 + β) * (L : ℝ) ^ d / ε) ^ (C * (1 + β))) ρ := by
  obtain ⟨C, hC, h⟩ :=
    exists_isNetworkOperator_registerInteraction_hypercubicOpen d ⟨0, Fact.out⟩ φ (R := R) hc u
  refine ⟨C, hC, fun L hL q hq ↦ ?_⟩
  rw [(h𝓗 L).boxMatrix_eq]
  exact h L hL q hq

end ThermalState

namespace CompactQED

/-- **The thermal states of truncated compact QED in `d` dimensions are gauge-invariant tensor
networks of polynomial bond dimension at every coupling and temperature**, for the fluxes
`|l_e| ≤ M` and for all static charges that occur. -/
theorem exists_isNetworkOperator_thermalState (d M : ℕ) (g : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∀ q : (Fin d → Fin L) → ℤ,
      (∃ l : HypercubicOpenLink L d → Icc (-(M : ℤ)) M,
        HasStaticCharge (hypercubicOpen L d) q l) →
      ∀ β : ℝ, 0 ≤ β → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ρ : Matrix (HypercubicOpenLink L d → Icc (-(M : ℤ)) M)
          (HypercubicOpenLink L d → Icc (-(M : ℤ)) M) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        staticChargeProjection (hypercubicOpen L d) q (Icc (-(M : ℤ)) M) * ρ = ρ ∧
        ρ * staticChargeProjection (hypercubicOpen L d) q (Icc (-(M : ℤ)) M) = ρ ∧
        traceNorm (ρ - projectedGibbsState
          (staticChargeProjection (hypercubicOpen L d) q (Icc (-(M : ℤ)) M))
          (boxMatrix ⟨lift, lift_injective⟩
            (hopData (hypercubicOpen L d) hypercubicOpenSquare g).diag
            (hoppingPart (hopData (hypercubicOpen L d) hypercubicOpenSquare g))) β) ≤ ε ∧
        IsNetworkOperator (X := fun _ : HypercubicOpenLink L d ↦ Icc (-(M : ℤ)) M)
          (hypercubicOpen L d).src (hypercubicOpen L d).dst (hypercubicOpen L d).src
          ((C * (1 + β) * (L : ℝ) ^ d / ε) ^ (C * (1 + β))) ρ := by
  have : Fact ((0 : ℤ) ∈ Icc (-(M : ℤ)) M) := ⟨mem_Icc.2 ⟨by omega, by omega⟩⟩
  refine exists_isNetworkOperator_of_isFluxSystem d (φ := fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2)
    (c := (g ^ 2)⁻¹ / 2) (by positivity) 1 fun L ↦ ?_
  have h := isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (g := g)
  exact ⟨h.diag, fun p l ↦ (h.perm p l).trans
    (congrArg (l + ·) (funext fun _ ↦ (mul_one _).symm)), h.coeff⟩

end CompactQED

namespace ZNLimit

/-- **The thermal states of `ℤ_N` gauge theory in `d` dimensions are gauge-invariant tensor networks
of polynomial bond dimension at every coupling and temperature**, for all static charges that occur.
The link spaces are those of the group and are not truncated. -/
theorem exists_isNetworkOperator_thermalState (d N : ℕ) [NeZero N] (g : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∀ q : (Fin d → Fin L) → ZMod N,
      (∃ l : HypercubicOpenLink L d → (univ : Finset (ZMod N)),
        HasStaticCharge (hypercubicOpen L d) q l) →
      ∀ β : ℝ, 0 ≤ β → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ρ : Matrix (HypercubicOpenLink L d → (univ : Finset (ZMod N)))
          (HypercubicOpenLink L d → (univ : Finset (ZMod N))) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        staticChargeProjection (hypercubicOpen L d) q univ * ρ = ρ ∧
        ρ * staticChargeProjection (hypercubicOpen L d) q univ = ρ ∧
        traceNorm (ρ - projectedGibbsState
          (staticChargeProjection (hypercubicOpen L d) q univ)
          (boxMatrix ⟨lift, lift_injective⟩
            (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g).diag
            (hoppingPart (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g))) β) ≤ ε ∧
        IsNetworkOperator (X := fun _ : HypercubicOpenLink L d ↦ (univ : Finset (ZMod N)))
          (hypercubicOpen L d).src (hypercubicOpen L d).dst (hypercubicOpen L d).src
          ((C * (1 + β) * (L : ℝ) ^ d / ε) ^ (C * (1 + β))) ρ := by
  have : Fact ((0 : ZMod N) ∈ (univ : Finset (ZMod N))) := ⟨mem_univ 0⟩
  refine exists_isNetworkOperator_of_isFluxSystem d
    (φ := fun z : ZMod N ↦ coupling N g * (1 - cos (2 * π / N * z.val)))
    (c := (g ^ 2)⁻¹ / 2) (by positivity) 1 fun L ↦ ?_
  have h := isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (g := g) N
  exact ⟨h.diag, fun p l ↦ (h.perm p l).trans
    (congrArg (l + ·) (funext fun _ ↦ (zsmul_one _).symm)), h.coeff⟩

end ZNLimit

end LGT

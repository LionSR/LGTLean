/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaugeTheoryGroundStates
import LGTLean.Examples.StaggeredQEDStrongCoupling
import LGTLean.States.GroundStatePEPS.Fermions

/-!
# The ground state of lattice QED with staggered fermions in 2+1 dimensions as a PEPS

Kogut–Susskind lattice QED with staggered fermions on the open square `{0, …, L - 1}²`, as in
`LGTLean/Examples/StaggeredQEDStrongCoupling.lean`, with the fluxes `|l_e| ≤ N`, `N ≥ 1`.

**Theorem** (`LGT.StaggeredQED.exists_isMatterPEPS`). Let `M ≥ 0`, `|t_e| ≤ v`, `1/g² ≤ v` and
`10368 e v < g²`. There are constants `C` and `κ` such that for every `L ≥ 2` the ground state `Ω`
among the states that obey Gauss' law with the staggered static charges is unique, with a gap of at
least `g²/2 - 144 e v`, and is within `2/L` of a unit vector that obeys Gauss' law exactly and whose
amplitudes, multiplied by the signs that eliminate the fermions, are those of a projected entangled
pair state of bond dimension at most `C L^κ`.

The constants depend on `g`, `M`, `v` and `N`, not on `L`. For the meaning of the signs and for what
is not claimed see `LGTLean/States/GroundStatePEPS/Fermions.lean`. The Hamiltonian is that of
arXiv:1503.02312, lines 450–530 and 1960–2010, with staggered static charges and masses; the
theorem is the library's own.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace StaggeredQED

open FluxMatter FluxTail GroundStatePEPS

/-- **The ground state of lattice QED with staggered fermions in 2+1 dimensions at strong coupling
is a gauge-invariant projected entangled pair state of polynomial bond dimension**, up to an error
`2/L` and up to the signs that eliminate the fermions. The massless theory `M = 0` is included. -/
theorem exists_isMatterPEPS {N : ℕ} (hN : 0 < N) {g M v : ℝ} (hg : g ≠ 0) (hM : 0 ≤ M)
    (hv : (g ^ 2)⁻¹ ≤ v) (hsmall : 10368 * Real.exp 1 * v < g ^ 2) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ L : ℕ, 2 ≤ L → ∀ [LinearOrder (Fin 2 → Fin L)]
      {t : HypercubicOpenLink L 2 → ℂ} {r : HypercubicOpenLink L 2 → ℕ}, (∀ e, ‖t e‖ ≤ v) →
      Function.Injective r →
      ∃ (E₀ : ℝ) (Ω Ψ : EuclideanSpace ℂ
          (((Fin 2 → Fin L) → Bool) × (HypercubicOpenLink L 2 → Icc (-(N : ℤ)) N))),
        IsSectorGroundState
          (truncatedHamiltonian (hypercubicOpen L 2) hypercubicOpenSquare g (mass M) t
            (Icc (-(N : ℤ)) N))
          (truncatedSector (hypercubicOpen L 2) vacuum (Icc (-(N : ℤ)) N)) Ω E₀
          (g ^ 2 / 2 - 144 * Real.exp 1 * v) ∧
        ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧
        (∀ c, Ψ c ≠ 0 → c ∈ truncatedSector (hypercubicOpen L 2) vacuum (Icc (-(N : ℤ)) N)) ∧
        IsMatterPEPS (0 : Icc (-(N : ℤ)) N) (C * (L : ℝ) ^ κ)
          fun c ↦ fluxSign (hypercubicOpen L 2) r (lift c.2) * Ψ c := by
  have h1 : (1 : ℤ) ∈ Icc (-(N : ℤ)) N := mem_Icc.2 ⟨by omega, by omega⟩
  obtain ⟨C, κ, hC, hκ, h⟩ := exists_isMatterPEPS_strongCoupling h1 (μ := M) hg hv hsmall
  refine ⟨C, κ, hC, hκ, fun L hL _ t r ht hr ↦ h L hL (fun x ↦ ?_) (fun x ↦ ?_) ht hr⟩
  · rw [mass]
    split_ifs
    · rw [abs_neg, abs_of_nonneg hM]
    · rw [abs_of_nonneg hM]
  · rw [excitationMass, mass]
    split_ifs <;> simpa using hM

end StaggeredQED

end LGT

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDStrongCouplingGap
import LGTLean.States.RectangularDomain

/-!
# The strict area law for compact QED without a cutoff, given the gap

**For every coupling `g ≠ 0` and every `Δ > 0` there is `C` such that `S(A) ≤ C |∂A|`** for every
`L`, every ground state `Ω` of compact QED on the `L × L` square lattice, on all integer fluxes,
with a gap `Δ` among the states without static charges, and every set `A` of vertices with their
outgoing links (`LGT.CompactQED.exists_fluxEntropy_le`). `C` depends on `g` and `Δ`
only.

**The gap is a hypothesis.** It is proved at strong coupling, for `40 e ≤ g⁴` with `e = exp 1`
(`LGT.CompactQED.exists_isGappedGroundStateOn_square`), and there the area law holds without a
hypothesis (`LGT.CompactQED.exists_fluxEntropy_le_of_strong`). For `19 ≤ g⁴` both are proved in
`LGTLean/Examples/CompactQEDClosedFluxAreaLaw.lean`. For the other couplings
nothing is proved about the gap here. The theorem is about two space dimensions and the gauge group
`U(1)`, and not about a continuum limit.

*Proof.* With a penalty for static charges the gap among the states without charges is a gap on all
states (`LGT.CompactQED.exists_isGappedGroundState_planarTerm`), and compact QED satisfies the
hypotheses of the general theorem `LGT.LocalCutoff.exists_configEntropy_le` for planar Hamiltonians,
with bounds that do not depend on `L` (`LGT.CompactQED.isPlanarHamiltonian_planarTerm`,
`LGT.CompactQED.hasSiteProducts_planarTerm`).

## Main results

* `LGT.CompactQED.exists_fluxEntropy_le` — **the area law, given the gap**.
* `LGT.CompactQED.exists_fluxEntropy_le_of_strong` — **the area law at strong
  coupling**, without a hypothesis.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, as formalized
  in TNLean. The manuscript was not consulted for this file. Its theorem is for spins with a fixed
  number of states and terms of bounded norm; the present Hamiltonian has neither.
-/

open ManyBody LGT.FluxTail LGT.PlanarLinks LGT.StrongCoupling LGT.LocalCutoff TNLean.PEPS
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

/-- **The strict area law for compact QED without a cutoff, given the gap.** For every coupling
`g ≠ 0` and every `Δ > 0` there is `C` with the following property. Let `Ω` be a normalized ground
state of the untruncated Kogut–Susskind Hamiltonian of compact QED on the `L × L` square lattice,
for any `L`, among the states without static charges, with a gap `Δ` among these states. Then for
every set `A` of vertices the entropy of `Ω` on the outgoing links of `A` is at most `C |∂A|`, with
`|∂A|` the number of edges between `A` and its complement.

`C` depends on `g` and `Δ` only: not on `L`, on `Ω` or on `A`. The electric fluxes are not cut off.
**The gap `Δ` is a hypothesis.** It is proved for `19 ≤ g⁴` only
(`LGT.CompactQED.exists_isGappedGroundStateOn_square_of_nineteen`). -/
theorem exists_fluxEntropy_le {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      ∀ A : Finset ↥(rectangularDomain L L), fluxEntropy Ω (linksOf A) ≤ ENNReal.ofReal
        (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨lam, hlam, k, hpen⟩ := exists_isGappedGroundState_planarTerm hg hΔ
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le (planarBounds hg hlam) (max (g ^ 2)⁻¹ lam) 3 hΔ
  exact ⟨C, hC, fun L Ω E₀ hsec A ↦ H (preconnected_rectangularDomain L)
    (isPlanarHamiltonian_planarTerm hg hlam k) (fun p ↦ hasSiteProducts_planarTerm g hlam k p)
    (hpen L Ω E₀ hsec) A⟩

/-- **The strict area law of compact QED without a cutoff at strong coupling, without a
hypothesis.** For `40 e ≤ g⁴` there is `C` such that for every `L` compact QED on the `L × L` square
lattice, on all integer fluxes, has a ground state `Ω` with a gap of at least `g²/2 - 4 e / g² > 0`
among the states without static charges, and the entropy of the outgoing links of every set `A` of
vertices is at most `C |∂A|`. `C` does not depend on `L` or `A`. -/
theorem exists_fluxEntropy_le_of_strong {g : ℝ} (hg : g ≠ 0)
    (hstrong : 40 * Real.exp 1 ≤ g ^ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ∃ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2) ∧
      ∀ A : Finset ↥(rectangularDomain L L), fluxEntropy Ω (linksOf A) ≤ ENNReal.ofReal
        (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨hΔ, H⟩ := exists_isGappedGroundStateOn_square hg hstrong
  obtain ⟨C, hC, HA⟩ := exists_fluxEntropy_le hg hΔ
  refine ⟨C, hC, fun L ↦ ?_⟩
  obtain ⟨Ω, E₀, hsec⟩ := H L
  exact ⟨Ω, E₀, hsec, HA L Ω E₀ hsec⟩

end CompactQED

end LGT

end

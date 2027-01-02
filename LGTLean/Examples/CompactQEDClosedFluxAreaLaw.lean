/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDAreaLaw
import LGTLean.Examples.CompactQEDPlaquetteGap

/-!
# The area law of compact QED for `g⁴ ≥ 19`, without a hypothesis

The area law of compact QED without a cutoff, `LGT.CompactQED.exists_fluxEntropy_le`, has the gap
among the states without static charges as a hypothesis. For `19 ≤ g⁴` this gap is proved, uniformly
in the size of the lattice (`LGT.CompactQED.exists_isGappedGroundStateOn_square_of_nineteen`).
Thus the area law holds without a gap hypothesis in that range.
-/

open ManyBody LGT.FluxTail LGT.PlanarLinks LGT.StrongCoupling
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

/-- **The strict area law of compact QED without a cutoff for `g⁴ ≥ 19`, without a hypothesis.**
There is `C` such that for every `L` compact QED on the `L × L` square lattice, on all integer
fluxes, has a ground state `Ω` with a gap of at least `(3/2) g²` among the states without static
charges, and the entropy of the outgoing links of every set `A` of vertices is at most `C |∂A|`. `C`
does not depend on `L` or `A`. -/
theorem exists_fluxEntropy_le_of_le {g : ℝ} (hg : 19 ≤ g ^ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ∃ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ (3 / 2 * g ^ 2) ∧
      ∀ A : Finset ↥(rectangularDomain L L), fluxEntropy Ω (linksOf A) ≤ ENNReal.ofReal
        (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    norm_num at hg
  obtain ⟨C, hC, HA⟩ := exists_fluxEntropy_le hg0 (by positivity : 0 < 3 / 2 * g ^ 2)
  refine ⟨C, hC, fun L ↦ ?_⟩
  obtain ⟨Ω, E₀, hsec⟩ := exists_isGappedGroundStateOn_square_of_nineteen hg L
  exact ⟨Ω, E₀, hsec, HA L Ω E₀ hsec⟩

end CompactQED

end LGT

end

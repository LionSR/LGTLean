/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TwoBoundaryValues
import LGTLean.Net.InversePositive.Perron

/-!
# Multiplicity at most two for the seventh Casimir

This uniform bound complements the simplicity results for the low
levels. A four-step recurrence alone allows up to four solutions.
The energy estimate rules out every state with vanishing two-stage
boundary data.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open LoopChart ManyBody.InversePositive

/-- **Every eigenspace has dimension at most two**, in all sectors
and for every spectral value of the seventh Casimir of
arXiv:2407.19181v2, Eq. (67). The conjecture before Eq. (76) asks
for a bound of one. See `LoopChart.LoopChain.boundary_injective`
for the two explicit coordinates. -/
theorem finrank_sector_inf_eigenspace_le_two (w : Bool × Fin 3 → ℕ) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 2 := by
  by_cases hd : 2 ≤ Module.finrank ℂ (sector w)
  · obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain hd
    exact Q.rank_le_two s n t (perronFor _) μ
  · exact (Submodule.finrank_mono inf_le_left).trans (by omega)

end LGT.SU3Vertex

end

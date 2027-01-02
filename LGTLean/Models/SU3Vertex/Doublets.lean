/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TwoBoundaryValues
import LGTLean.Net.InversePositive.Perron

/-!
# Every eigenvalue of the seventh Casimir operator has multiplicity at most two

For six labels `w = (p_I, q_I)`, the numbers of triplet and antitriplet bosons on the three legs,
the sector `sector w` is the span of the naive kets with these labels in the Fock space of a
trivalent `SU(3)` vertex. It is finite-dimensional and represents the space of intertwiners (the
multiplicity space) of three irreducible representations. The seventh Casimir operator is
`C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`), where `T_A`, `T_B` are the determinants of the
annihilation operators of the two species.

This file states, for all labels `w` and all complex `μ`, that `dim (sector w ⊓ ker (C_T - μ)) ≤ 2`.
The proof uses only an energy estimate: for `μ ≠ 0` the eigenspace is isomorphic to one of a product
`A B` of two five-diagonal matrices, and there the two numbers `v_0` and `(B v)_0` determine the
eigenvector `v` (`LoopChain.boundary_injective` in `TwoBoundaryValues.lean`). The optimal bound one
is `finrank_sector_inf_seventh_eigenspace_le_one` in `SeventhSpectrum.lean`, whose proof needs a
longer argument.

## Main results

* `LGT.SU3Vertex.finrank_sector_inf_eigenspace_le_two`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open LoopChart ManyBody.InversePositive

/-- **Every eigenspace has dimension at most two**, in all sectors and for every spectral value of
the seventh Casimir operator of arXiv:2407.19181v2, Eq. (67). The conjecture before Eq. (76) asks
for a bound of one, which is `finrank_sector_inf_seventh_eigenspace_le_one`. -/
theorem finrank_sector_inf_eigenspace_le_two (w : Bool × Fin 3 → ℕ) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 2 := by
  by_cases hd : 2 ≤ Module.finrank ℂ (sector w)
  · obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain hd
    exact Q.rank_le_two s n t (perronFor _) μ
  · exact (Submodule.finrank_mono inf_le_left).trans (by omega)

end LGT.SU3Vertex

end

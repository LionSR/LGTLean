/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SingleObservation
import LGTLean.Models.SU3Vertex.GenericSimplicity
import LGTLean.Net.InversePositive.Perron

/-!
# The seventh Casimir operator of a trivalent `SU(3)` vertex has simple spectrum

For six labels `w = (p_I, q_I)`, the numbers of triplet and antitriplet bosons on the three legs,
the sector `sector w` is the span of the naive kets with these labels in the Fock space of a
trivalent `SU(3)` vertex. It is finite-dimensional and represents the space of intertwiners (the
multiplicity space) of three irreducible representations. The seventh Casimir operator is
`C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`), where `T_A`, `T_B` are the determinants of the
annihilation operators of the two species.

Kadam, Naskar, Raychowdhury and Stryker conjecture just before Eq. (76) of arXiv:2407.19181v2 that
the operator of Eq. (67) has lowest eigenvalue zero and is nondegenerate in every sector. The
first statement, and the simplicity of the eigenvalue zero, are in `SeventhCasimir.lean`. This
file proves the second:

* for all labels `w` and all complex `μ`, `dim (sector w ⊓ ker (C_T - μ)) ≤ 1`;
* every sector has an orthonormal basis of eigenvectors of `C_T` with pairwise distinct real
  eigenvalues.

There is no bound on the six labels or the dimension of the sector.

The proof. In dimension at most one there is nothing to show. In a sector of dimension `n + 2` the
positive eigenvalues of a multiple of `C_T` are, with multiplicity, the eigenvalues of a product
`A B` of two real five-diagonal matrices of order `n + 1` (`LoopChain.rank_transfer`). On each
eigenspace of `A B` one coordinate, the first or the last, determines the vector
(`LoopChain.observation_injective` in `SingleObservation.lean`).

## Main results

* `LGT.SU3Vertex.finrank_sector_inf_seventh_eigenspace_le_one` — **every eigenvalue is simple in
  every sector.**
* `LGT.SU3Vertex.exists_orthonormal_seventhCasimir` — the orthonormal eigenbasis.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open LoopChart ManyBody.InversePositive

/-- **Every eigenspace of the seventh Casimir operator in a fixed sector has dimension at most
one**, for all labels `w` and all complex `μ`. This proves the nondegeneracy claim before Eq. (76)
of arXiv:2407.19181v2 for the operator of Eq. (67). -/
theorem finrank_sector_inf_seventh_eigenspace_le_one (w : Bool × Fin 3 → ℕ) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1 := by
  by_cases hd : 2 ≤ Module.finrank ℂ (sector w)
  · obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain hd
    exact Q.rank_transfer s n t le_rfl
      (fun _ hr ↦ Q.rank_realLevel_le_one n t (perronFor _) hr) μ
  exact (Submodule.finrank_mono inf_le_left).trans (by omega)

/-- **The six labels and the seventh Casimir operator separate states.** Every sector has an
orthonormal basis of eigenvectors with pairwise distinct real eigenvalues of the operator of
arXiv:2407.19181v2, Eq. (67). -/
theorem exists_orthonormal_seventhCasimir (w : Bool × Fin 3 → ℕ) :
    ∃ (n : ℕ) (b : Fin n → Fock) (μ : Fin n → ℝ), Orthonormal ℂ b ∧
      Submodule.span ℂ (Set.range b) = sector w ∧ Function.Injective μ ∧
        ∀ i, seventhCasimir (b i) = (μ i : ℂ) • b i :=
  exists_orthonormal_seventhCasimir_of_simple (finrank_sector_inf_seventh_eigenspace_le_one w)

end LGT.SU3Vertex

end

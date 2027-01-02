/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SingleObservation
import LGTLean.Models.SU3Vertex.GenericSimplicity
import LGTLean.Net.InversePositive.Perron

/-!
# The seventh Casimir has simple spectrum in every sector

For the trivalent SU(3) vertex, Kadam, Naskar, Raychowdhury and
Stryker conjecture just before Eq. (76) of arXiv:2407.19181v2 that
the operator of Eq. (67) has lowest eigenvalue zero and is
nondegenerate in every sector. The kernel result is in
`SeventhCasimir`. For positive eigenvalues, transfer to the two
five-diagonal factors and apply the one-observation theorem.
There is no bound on the six labels or the sector dimension.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open LoopChart ManyBody.InversePositive

/-- **Every eigenspace of the seventh Casimir in a fixed sector has
dimension at most one.** This proves the nondegeneracy claim before
Eq. (76) of arXiv:2407.19181v2 for the operator of Eq. (67). -/
theorem finrank_sector_inf_seventh_eigenspace_le_one (w : Bool × Fin 3 → ℕ) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir μ) ≤ 1 := by
  by_cases hd : 2 ≤ Module.finrank ℂ (sector w)
  · obtain ⟨Q, s, n, t, rfl⟩ := exists_long_chain hd
    exact Q.rank_transfer s n t le_rfl
      (fun _ hr ↦ Q.rank_realLevel_le_one n t (perronFor _) hr) μ
  exact (Submodule.finrank_mono inf_le_left).trans (by omega)

/-- **The six number labels and the seventh Casimir separate states.**
Every sector has an orthonormal basis with pairwise distinct real
eigenvalues of the operator of arXiv:2407.19181v2, Eq. (67). -/
theorem exists_orthonormal_seventhCasimir (w : Bool × Fin 3 → ℕ) :
    ∃ (n : ℕ) (b : Fin n → Fock) (μ : Fin n → ℝ), Orthonormal ℂ b ∧
      Submodule.span ℂ (Set.range b) = sector w ∧ Function.Injective μ ∧
        ∀ i, seventhCasimir (b i) = (μ i : ℂ) • b i :=
  exists_orthonormal_seventhCasimir_of_simple (finrank_sector_inf_seventh_eigenspace_le_one w)

end LGT.SU3Vertex

end

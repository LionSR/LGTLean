/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballDiagonalEdge
import LGTLean.Models.YangMills.SymmetricCosines

/-!
# The `SU(3)` band at a momentum depends only on the cosines of its components

Let `M(k)` be the matrix of the first band of energies of pure `SU(3)` gauge theory on `ℤ^D`, for
the Hamiltonian `a ∑_e E_e² + β ∑_p (tr U_p + h.c.)` with `β < 0`. The indices of `M(k)` are the
`D (D - 1)` pairs of different directions, and `E(k)` is its least eigenvalue. The hypothesis
`IsGlueballEdgeThree a β g δ η σ M E` (in `LGTLean/Examples/GlueballQuadraticThree.lean`) contains
a Hermitian matrix family `N(k)` with the same characteristic polynomials which has all lattice
symmetries.

Because of the reflections, the characteristic polynomial depends only on the numbers `cos k_μ`.
If `m` of these are different, the permutations of axes with equal cosines reduce the spectral
problem to a matrix of size at most `9 m²`. If all cosines are equal, only the five branches of
`IsDiagonalThree` occur.

## Main results

* `LGT.YangMills.IsGlueballEdgeThree.charpoly_eq`: the dependence on the cosines.
* `LGT.YangMills.IsGlueballEdgeThree.tables`: the reduced matrix, with multiplicities.
* `LGT.YangMills.IsGlueballEdgeThree.levels_le`: at most `min (D (D - 1)) (9 m²)` different
  eigenvalues.
* `LGT.YangMills.IsGlueballEdgeThree.diagonals`: the case of equal cosines.
-/

open Matrix ManyBody ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β g δ η : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}
  {E : (Fin D → ℝ) → ℝ} {F : PairMode → ℝ → ℝ}

namespace IsGlueballEdgeThree

variable (h : IsGlueballEdgeThree a β g δ η σ M E)

include h

/-- There is one family `N` with the characteristic polynomials of `M` such that for every momentum
`x` the following holds. With each component replaced by `arccos (cos x_i)`, `N` is invariant under
the permutations of the axes with equal cosines. For every choice `u` of marked axes, its quotient
by the orbits of the pairs of axes is a Hermitian matrix whose eigenvalues, with weights, give all
roots of the characteristic polynomial of `M(x)` and their multiplicities. -/
theorem tables :
    ∃ N, IsBlochRepresentative M N ∧ ∀ x : Fin D → ℝ, ∀ u : PairMarkers (cosineLabel x),
      IsColoredPairMatrix (N fun i ↦ foldMomentum x i) (cosineLabel x) ∧
      IsSpectralTable (M fun i ↦ x i).charpoly
        (normalizedQuotient u.cell (u.quotient (N fun i ↦ foldMomentum x i)))
        (cellWeight u.cell u.rep) := by
  obtain ⟨N, hN, hs, -⟩ := h.representative
  exact ⟨N, hN, fun x u ↦ ⟨hs.folded x, hs.table hN h.dispersion.dim x u⟩⟩

/-- If the momentum `x` has `m` different component cosines, `M(x)` has at most
`min (D (D - 1)) (9 m²)` different eigenvalues. -/
theorem levels_le (x : Fin D → ℝ) :
    (spectrum ℂ (M fun i ↦ x i)).ncard ≤
      min (D.choose 2 * 2) (9 * (Fintype.card (Cosines x)) ^ 2) := by
  obtain ⟨N, hN, ht⟩ := h.tables
  have hd := h.dispersion.dim
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u⟩ := exists_pairMarkers (cosineLabel x)
  have he : spectrum ℂ (M fun i ↦ x i) = {z | (M fun i ↦ x i).charpoly.IsRoot z} :=
    Set.ext fun _ ↦ Matrix.mem_spectrum_iff_isRoot_charpoly
  rw [he]
  exact (ht x u).2.ncard_le.trans (card_cosine_cells u)

/-- If `cos x_i = cos y_i` for all `i`, then `M(x)` and `M(y)` have the same characteristic
polynomial. -/
theorem charpoly_eq {x y : Fin D → ℝ} (he : ∀ i, Real.cos (x i) = Real.cos (y i)) :
    (M fun i ↦ x i).charpoly = (M fun i ↦ y i).charpoly := by
  obtain ⟨_, hN, hs, -⟩ := h.representative
  exact (hs.charpoly hN).eq_of_cos hN.periodic_charpoly he

/-- If `cos x_i = cos t` for all `i`, then the characteristic polynomial of `M(x)` is
`∏_j (X - F_j(t))^{d_j}` with the five branches of the diagonal, and the least eigenvalue is
`E(x) = F_evenUniform(t)`. -/
theorem diagonals (hf : IsDiagonalThree a β (E 0) δ η M F)
    (x : Fin D → ℝ) (t : ℝ) (he : ∀ i, Real.cos (x i) = Real.cos t) :
    HasSpectralFactors (M fun i ↦ x i) (PairMode.multiplicity D) (fun j ↦ F j t) ∧
      E x = F .evenUniform t := by
  have hc := h.charpoly_eq (y := fun _ ↦ t) he
  exact ⟨hc.trans (hf.factors t),
    (h.dispersion.congr_energy hc).trans (hf.bottom h.dispersion t)⟩

end IsGlueballEdgeThree

end LGT.YangMills

end

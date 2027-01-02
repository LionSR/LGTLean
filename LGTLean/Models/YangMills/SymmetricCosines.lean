/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SymmetricDiagonal
import LGTLean.Reduction.BlochCosines
import LGTLean.Net.PairAssembly
import LGTLean.Net.OrbitEigenvectors

/-!
# Reduction of the glueball matrix at momenta with equal cosines

*Setting.* `N(k)` is the Hermitian analytic matrix on the oriented planes with the characteristic
polynomial of the glueball matrix `M(k)` (`IsBlochRepresentative M N`), covariant under permutations
and reflections of the axes and reversal of the orientation (`IsSymmetricSymbol`).

Let `x` be a real momentum whose components have `m` different cosines. Reflections of the axes
change the signs of components, so that `M(x)` has the spectrum of `N` at the folded momentum
`arccos (cos x_i)`. The latter is invariant under the permutations of axes with equal cosines; call
the cosine of an axis its colour.

Mark at most two axes of every colour (`PairMarkers`, `Net/PairMarkers.lean`), so that the axes fall
into at most `3 m` classes. A cell is the set of the oriented planes whose two axes belong to given
classes. The whole spectrum of `M(x)` is that of one Hermitian matrix on the cells, of size at most
`min (D (D - 1), 9 m²)`, and the multiplicities are obtained from its eigenvectors and an explicit
weight of each cell. The statement includes momenta where eigenvalues cross.

## Main definitions

* `LGT.YangMills.Cosines`, `LGT.YangMills.cosineLabel`: the cosines, as colours of the axes.

## Main results

* `LGT.YangMills.card_cosine_cells`: the number of cells.
* `LGT.YangMills.IsSymmetricSymbol.table`: eigenvalues and multiplicities of `M(x)`.
-/

open Matrix ManyBody ManyBody.ArrowPair Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ}
  {M N : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}

/-- The set of the different values `cos x_i` of the components of a momentum. -/
abbrev Cosines (x : Fin D → ℝ) := Set.range (fun i ↦ Real.cos (x i))

/-- The colour of the axis `i`: the value `cos x_i`. -/
def cosineLabel (x : Fin D → ℝ) : Fin D → Cosines x := Set.rangeFactorization _

/-- A momentum in dimension `D` has at most `D` different cosines. -/
theorem card_cosines_le (x : Fin D → ℝ) : Fintype.card (Cosines x) ≤ D := by
  simpa using Fintype.card_range_le (fun i ↦ Real.cos (x i))

/-- For every choice of marked axes the number of cells is at most `min (D (D - 1)) (9 m²)`, where
`m` is the number of different cosines. -/
theorem card_cosine_cells {x : Fin D → ℝ} (u : PairMarkers (cosineLabel x)) :
    Fintype.card u.Cell ≤ min (D.choose 2 * 2) (9 * (Fintype.card (Cosines x)) ^ 2) := by
  simpa only [ArrowPair, Fintype.card_prod, card_pairIndex, Fintype.card_fin,
    Fintype.card_bool] using u.card_le

namespace IsSymmetricSymbol

variable (hs : IsSymmetricSymbol Prod.fst axisOrientedPair reflectionPair (reversePair D) N)

include hs

/-- If the components of `y` are equal on axes of the same colour, then `N(y)` is invariant under
the permutations of the axes that preserve the colours. -/
theorem colored {C : Type*} (f : Fin D → C) (y : Fin D → ℝ)
    (hf : ∀ i j, f i = f j → y i = y j) :
    IsColoredPairMatrix (N fun i ↦ y i) f := by
  intro σ hσ p q
  have he (p) : relabel σ p = axisOrientedPair σ p := ArrowPair.ext
    (by rw [src_relabel, (axes_endpoints σ p).1])
    (by rw [dst_relabel, (axes_endpoints σ p).2])
  have hy : axisMomentum σ y = y := funext fun i ↦ hf _ _
    ((congrArg f (σ.apply_symm_apply i)).symm.trans (hσ (σ.symm i))).symm
  simpa only [he, hy, one_mul, mul_one] using hs.axes σ y p q

/-- At the folded momentum `arccos (cos x_i)` the matrix `N` is invariant under the permutations of
axes with equal cosines. -/
theorem folded (x : Fin D → ℝ) :
    IsColoredPairMatrix (N fun i ↦ foldMomentum x i) (cosineLabel x) :=
  hs.colored _ _ fun _ _ e ↦ congrArg Real.arccos (congrArg Subtype.val e)

/-- **All eigenvalues of `M(x)` with their multiplicities** from one Hermitian matrix on the cells:
a number is an eigenvalue of `M(x)` if and only if it is one of the matrix `normalizedQuotient`,
assembled from entries of `N` at the folded momentum, and its multiplicity is given by the weights
of the cells, for `D ≥ 2`. -/
theorem table (hN : IsBlochRepresentative M N) (hD : 2 ≤ D) (x : Fin D → ℝ)
    (u : PairMarkers (cosineLabel x)) :
    IsSpectralTable (M fun i ↦ x i).charpoly
      (normalizedQuotient u.cell (u.quotient (N fun i ↦ foldMomentum x i)))
      (cellWeight u.cell u.rep) := by
  have hQ : Nonempty (Plane D) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr zero_lt_one⟩⟩
  have hu : Nonempty u.Cell := Nonempty.map u.cell inferInstance
  rw [← hN.fold (hs.charpoly hN)]
  exact (u.compression (hs.folded x)).table (hN.hermitian _)

end IsSymmetricSymbol

end LGT.YangMills

end

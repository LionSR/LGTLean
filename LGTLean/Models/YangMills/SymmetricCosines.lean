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
# Full multiplicities on momentum strata

Group axes by the cosine of their momentum. For any `m` distinct
cosines, one Hermitian matrix of order at most `9 m²` gives the full
spectrum with multiplicities. It is assembled from entries of the
Hermitian representative at the folded momentum. This is an exact
symmetry reduction, valid at band crossings.
-/

open Matrix ManyBody ManyBody.ArrowPair Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ}
  {M N : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}

/-- The distinct values of the component cosines. -/
abbrev Cosines (x : Fin D → ℝ) := Set.range (fun i ↦ Real.cos (x i))

/-- Group axes by their component cosines, removing unused labels. -/
def cosineLabel (x : Fin D → ℝ) : Fin D → Cosines x := Set.rangeFactorization _

theorem card_cosines_le (x : Fin D → ℝ) : Fintype.card (Cosines x) ≤ D := by
  simpa using Fintype.card_range_le (fun i ↦ Real.cos (x i))

/-- Size control for *every* valid choice of anchors. -/
theorem card_cosine_cells {x : Fin D → ℝ} (u : PairMarkers (cosineLabel x)) :
    Fintype.card u.Cell ≤ min (D.choose 2 * 2) (9 * (Fintype.card (Cosines x)) ^ 2) := by
  simpa only [ArrowPair, Fintype.card_prod, card_pairIndex, Fintype.card_fin,
    Fintype.card_bool] using u.card_le

namespace IsSymmetricSymbol

variable (hs : IsSymmetricSymbol Prod.fst axisOrientedPair reflectionPair (reversePair D) N)

include hs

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

theorem folded (x : Fin D → ℝ) :
    IsColoredPairMatrix (N fun i ↦ foldMomentum x i) (cosineLabel x) :=
  hs.colored _ _ fun _ _ e ↦ congrArg Real.arccos (congrArg Subtype.val e)

/-- **All eigenvalues and algebraic multiplicities** from one smaller
Hermitian eigensystem. `PairMarkers.assemble` gives each input entry
using at most seven samples of `N` and the vertex histogram. -/
theorem table (hN : IsBlochRepresentative M N) (hD : 2 ≤ D) (x : Fin D → ℝ)
    (u : PairMarkers (cosineLabel x)) :
    IsSpectralTable (M fun i ↦ x i).charpoly
      (normalizedQuotient u.cell (u.quotient (N fun i ↦ foldMomentum x i)))
      (cellWeight u.cell u.rep) := by
  have hQ : Nonempty (Directions D) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr zero_lt_one⟩⟩
  have hu : Nonempty u.Cell := Nonempty.map u.cell inferInstance
  rw [← hN.fold (hs.charpoly hN)]
  exact (u.compression (hs.folded x)).table (hN.hermitian _)

end IsSymmetricSymbol

end LGT.YangMills

end

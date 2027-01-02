/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballDiagonalEdge
import LGTLean.Models.YangMills.SymmetricCosines

/-!
# Computing the SU(3) glueball spectrum by distinct cosines

At a momentum with `m` distinct component cosines the exact spectral
problem has size at most `9 m²`, with a seven-sample entry formula.
The sampled entries are those of the infinite-volume representative.
This reduction does not itself compute those entries. On all the
diagonals (`m = 1`) the sharper five-label theorem applies.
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

/-- One fixed representative works on *all* momentum strata and for
every valid choice of marked axes. -/
theorem tables :
    ∃ N, IsBlochRepresentative M N ∧ ∀ x : Fin D → ℝ, ∀ u : PairMarkers (cosineLabel x),
      IsColoredPairMatrix (N fun i ↦ foldMomentum x i) (cosineLabel x) ∧
      IsSpectralTable (M fun i ↦ x i).charpoly
        (normalizedQuotient u.cell (u.quotient (N fun i ↦ foldMomentum x i)))
        (cellWeight u.cell u.rep) := by
  obtain ⟨N, hN, hs, -⟩ := h.representative
  exact ⟨N, hN, fun x u ↦ ⟨hs.folded x, hs.table hN h.dispersion.dim x u⟩⟩

/-- **A bound independent of dimension at fixed cosine count.** -/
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

theorem charpoly_eq {x y : Fin D → ℝ} (he : ∀ i, Real.cos (x i) = Real.cos (y i)) :
    (M fun i ↦ x i).charpoly = (M fun i ↦ y i).charpoly := by
  obtain ⟨_, hN, hs, -⟩ := h.representative
  exact (hs.charpoly hN).eq_of_cos hN.periodic_charpoly he

/-- The same five branches describe every choice of signs and periods
on the diagonal. In particular the uniform label always gives the
bottom, even on the boundary of the momentum cube. -/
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

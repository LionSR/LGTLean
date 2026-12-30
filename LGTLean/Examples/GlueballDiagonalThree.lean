/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballQuadraticThree
import LGTLean.Models.YangMills.DiagonalModelThree
import LGTLean.Models.YangMills.DiagonalEndpoints
import LGTLean.Reduction.PairPencil
import LGTLean.Net.PairFactors

/-!
# Five analytic branches of the interacting SU(3) glueball on the diagonal

The spectrum at momentum `(t,…,t)` has at most five energies, with
explicit multiplicities. Each label has an absolute error, a relative
error above the vacuum gap and a two-momentum estimate measuring the
slope in `cos t`. These bounds apply to the same label through crossings.
At opposite ends of the diagonal different sectors coalesce.
-/

open Matrix ManyBody ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β g δ η : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
  {E : (Fin D → ℝ) → ℝ} {F : PairMode → ℝ → ℝ}

/-- Complete diagonal dispersion, including the two special momenta.
Only labels of positive multiplicity have physical content. -/
structure IsDiagonalThree (a β m δ η : ℝ)
    (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
    (F : PairMode → ℝ → ℝ) : Prop where
  dim : 2 ≤ D
  weak : 0 < a ∧ β < 0 ∧ |β| * D ≤ a
  nonneg : 0 ≤ η
  small : η ≤ 1 / 32
  factors : ∀ t : ℝ, HasSpectralFactors (M fun _ ↦ t) (PairMode.multiplicity D) (fun j ↦ F j t)
  analytic : ∀ j x, AnalyticAt ℝ (F j) x
  periodic : ∀ j, Function.Periodic (F j) (2 * Real.pi)
  compare : ∀ j, 0 < PairMode.multiplicity D j → ∀ t,
    let y := energy D (diagonalModelThree D a β t) j
    |F j t - y| ≤ δ ∧ |(F j t - m) - (y - evenThreshold D a β)| ≤ η * (y - evenThreshold D a β)
  difference : ∀ j, 0 < PairMode.multiplicity D j → ∀ x y,
    |F j x - F j y - diagonalSlope D j * weightThree a β * (Real.cos y - Real.cos x)| ≤
      4 * η * weightThree a β * (D * |Real.cos x - Real.cos y|)
  odd_rest : F .oddStandard 0 = F .oddResidual 0
  even_corner : F .evenUniform Real.pi = F .evenResidual Real.pi ∧
    F .evenStandard Real.pi = F .evenResidual Real.pi

/-- **The full diagonal with multiplicity, analytic labels and slope bounds.**
The result applies to the exact physical matrix in the infinite lattice.
There is no requirement that its roots vary without crossings. -/
theorem IsGlueballEdgeThree.diagonal (h : IsGlueballEdgeThree a β g δ η σ M E) :
    ∃ F, IsDiagonalThree a β (E 0) δ η M F := by
  obtain ⟨N,hN,hs,hdiff,hcomp⟩ := h.representative
  let F (j : PairMode) (t : ℝ) := energy D (diagonalCoefficients N t) j
  have hd := h.dispersion.dim
  have hn : 2 ≤ Fintype.card (Fin D) := by simpa
  have hq : Nonempty (ArrowPair (Fin D)) :=
    ⟨(⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr zero_lt_one⟩,false)⟩
  refine ⟨F, hd, h.weak, h.dispersion.nonneg, h.small, fun t ↦ ?_,
    analytic_diagonal_energy hN, periodic_diagonal_energy hN,
    fun j hj t ↦ ?_, fun j hj x y ↦ ?_, ?_, ?_⟩
  · exact (hs.charpoly_diagonal hN hd t).trans (PairMode.polynomial_eq _ _)
  · have hc := hcomp (fun _ ↦ t)
    rw [hs.diagonal hN t, blochThree_diagonal] at hc
    simpa only [Fintype.card_fin] using hc.pair_mode hn (j := j) (by simpa)
  · have hc := hdiff (fun _ ↦ x) (fun _ ↦ y)
    unfold ControlsDifference at hc
    simp only [hs.diagonal hN, blochThree_diagonal, waveDifference_diagonal] at hc
    have hh := pair_mode_difference hn (j := j) (by simpa) hc
    dsimp only at hh
    rw [Fintype.card_fin] at hh
    unfold F
    rw [← diagonalModelThree_sub]
    exact le_trans (le_of_eq (congrArg abs (by ring))) hh
  · simp [F, energy, hs.odd_rest hN]
  · obtain ⟨hy,hz⟩ := hs.even_corner hN
    simp [F, energy, hy, hz]

end LGT.YangMills

end

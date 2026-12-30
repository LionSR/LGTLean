/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteSymmetry
import LGTLean.Net.AnalyticPairModes
import LGTLean.Reduction.AnalyticBand

/-!
# Analytic symmetry sectors along the momentum diagonal

Axis permutations leave every point of the diagonal fixed. Together
with charge conjugation they reduce the interacting matrix to five
parameters. None of the arguments use perturbative separation.
-/

open Matrix ManyBody ManyBody.ArrowPair ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ}
  {M N : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
  {x : ℝ}

theorem axes_endpoints (σ : Equiv.Perm (Fin D)) (p : ArrowPair (Fin D)) :
    src (axisOrientedPair σ p) = σ (src p) ∧ dst (axisOrientedPair σ p) = σ (dst p) := by
  change src (axisPair σ p.1, axisSign σ p.1 p.2) = _ ∧
    dst (axisPair σ p.1, axisSign σ p.1 p.2) = _
  by_cases h : σ p.1.val.1 < σ p.1.val.2 <;> cases hp : p.2 <;>
    simp [src, dst, axisSign, axisPair, h, hp]

/-- The actual coefficients of the symmetry sectors. -/
def diagonalCoefficients (N : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
    (t : ℝ) : PairCoefficients :=
  pairCoefficients (N fun _ ↦ t)

namespace IsSymmetricSymbol

variable (hs : IsSymmetricSymbol Prod.fst axisOrientedPair reflectionPair (reversePair D) N)

include hs

/-- **Five exact parameters** on a line of high symmetry, obtained
directly from the infinite-volume representative. -/
theorem diagonal (hN : IsBlochRepresentative M N) (t : ℝ) :
    (N fun _ ↦ t) = pairOperator (Fin D) (diagonalCoefficients N t) := by
  refine eq_pairOperator (hN.hermitian fun _ ↦ t) ?_ (hs.reverse fun _ ↦ t)
  intro σ p q u v hu₁ hu₂ hv₁ hv₂
  have h1 : axisOrientedPair σ p = u := ArrowPair.ext
    ((axes_endpoints σ p).1.trans hu₁) ((axes_endpoints σ p).2.trans hu₂)
  have h2 : axisOrientedPair σ q = v := ArrowPair.ext
    ((axes_endpoints σ q).1.trans hv₁) ((axes_endpoints σ q).2.trans hv₂)
  have h := hs.axes σ (fun _ ↦ t) p q
  rw [h1, h2, one_mul, mul_one] at h
  exact h.symm

theorem charpoly_diagonal (hN : IsBlochRepresentative M N) (hD : 2 ≤ D) (t : ℝ) :
    (M fun _ ↦ (t : ℂ)).charpoly = polynomial D (diagonalCoefficients N t) := by
  rw [← hN.charpoly (fun _ ↦ t), hs.diagonal hN,
    charpoly_pairOperator (by simpa using hD), Fintype.card_fin]

end IsSymmetricSymbol

theorem analytic_diagonal_energy (hN : IsBlochRepresentative M N) (j : PairMode) (t : ℝ) :
    AnalyticAt ℝ (fun x ↦ energy D (diagonalCoefficients N x) j) t := by
  have h : AnalyticAt ℝ (fun (x : ℝ) (_ : Fin D) ↦ x) t :=
    analyticAt_pi_iff.mpr fun _ ↦ analyticAt_id
  exact analyticAt_pair_energy (F := fun x ↦ N fun _ ↦ x)
    (fun p q ↦ (hN.analytic_real p q _).comp h) D j

theorem periodic_diagonal_energy (hN : IsBlochRepresentative M N) (j : PairMode) :
    Function.Periodic (fun x ↦ energy D (diagonalCoefficients N x) j) (2 * Real.pi) := by
  intro t
  have hp := hN.periodic (fun _ ↦ (t : ℂ)) (fun _ ↦ 1)
  simp only [Int.cast_one, mul_one] at hp
  simp only [diagonalCoefficients, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, hp]

end LGT.YangMills

end

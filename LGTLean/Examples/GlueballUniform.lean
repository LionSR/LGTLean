/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballForm
import LGTLean.Examples.GlueballSecondOrderMatrix
import LGTLean.Models.YangMills.GlueballMatrixThree

/-!
# The oriented square matrix at a uniform real coupling

Every square has `8 D - 12` neighbours. When all the magnetic coefficients
are `-x`, the diagonal is constant and the hopping between two different
squares depends only on how they traverse their common link. This is
the uniform case of the general-colour extension of the first band in
`mission.yaml`.
-/

open Matrix ManyBody LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

theorem diagonalShift_const (hL : 3 ≤ L) (N : ℕ) (p : PlaquetteIndex L D) (x : ℝ) :
    diagonalShift N (fun _ ↦ -(x : ℂ)) p =
      (singleSquareShift N - (8 * D - 12) * (parallelExchange N + oppositeExchange N)) *
        x ^ 2 := by
  simp only [diagonalShift, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, sum_card_inter_links hL]
  ring

theorem glueballMatrix_const_neg (hL : 3 ≤ L) (N : ℕ) (a x : ℝ)
    (i j : PlaquetteIndex L D × Bool) :
    glueballMatrix N a (fun _ ↦ -(x : ℂ)) i j =
      ((if i = j then
          (singleSquareShift N - (8 * D - 12) * (parallelExchange N + oppositeExchange N)) *
            (x ^ 2 / a)
        else if i.1 = j.1 then orientationShift N * (x ^ 2 / a)
        else -squareExchange N i j * (x ^ 2 / a) : ℝ) : ℂ) := by
  rw [glueballMatrix, Matrix.of_apply, glueballForm, diagonalShift_const hL,
    loopCoefficient_const_neg, loopCoefficient_const_neg, ← Complex.ofReal_neg,
    orientationAmplitude_real]
  split_ifs <;> simp only [Complex.star_def, Complex.conj_ofReal, div_eq_mul_inv] <;>
    push_cast <;> ring

/-- Reversing both orientations leaves the correction unchanged. -/
theorem glueballMatrix_flip (hL : 3 ≤ L) (N : ℕ) (a x : ℝ)
    (p : PlaquetteIndex L D) (s : Bool) (q : PlaquetteIndex L D) (s' : Bool) :
    glueballMatrix N a (fun _ ↦ -(x : ℂ)) (p, !s) (q, !s') =
      glueballMatrix N a (fun _ ↦ -(x : ℂ)) (p, s) (q, s') := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h := squareExchange_flipLoop N (p, s) (q, s')
  simp only [flipLoop] at h
  simp [glueballMatrix_const_neg hL, h]

end LGT.YangMills

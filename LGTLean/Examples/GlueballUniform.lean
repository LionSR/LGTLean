/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballForm
import LGTLean.Examples.GlueballSecondOrderMatrix
import LGTLean.Models.YangMills.GlueballMatrixThree

/-!
# The second-order matrix of the first glueball band at a uniform real coupling

On the torus `(ℤ/L)^D` let `H = a ∑_e E_e² + ∑_p (β_p tr U_p + h.c.)` be the Hamiltonian of pure
`SU(N)` gauge theory. The energy of one oriented plaquette loop to second order in `β`, relative
to the vacuum and to the electric energy of the loop, is given by the matrix
`glueballMatrix N a β`, indexed by oriented plaquettes `(p, s)`
(`LGTLean/Examples/GlueballForm.lean`). Its diagonal contains `diagonalShift`, and its entries
between different plaquettes come from a common link.

This file evaluates the matrix at `β_p = -x` with `x` real and `L ≥ 3`. Every plaquette then has
`8 D - 12` neighbours with a common link, and the matrix is `x² / a` times

* `σ - (8 D - 12) (p_N + o_N)` on the diagonal, with `σ = singleSquareShift N`,
  `p_N = parallelExchange N` and `o_N = oppositeExchange N`;
* `orientationShift N` between the two orientations of one plaquette;
* `-squareExchange N i j` between different plaquettes, which is `-p_N` or `-o_N` according to
  whether they traverse a common link in the same or in the opposite direction, and `0` without a
  common link.

## Main results

* `LGT.YangMills.glueballMatrix_const_neg`: this formula.
* `LGT.YangMills.glueballMatrix_flip`: invariance under the reversal of all orientations.
-/

open Matrix ManyBody LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

/-- At `β_p = -x` for all `p`, and for `L ≥ 3`, the diagonal second-order energy of a plaquette is
`(singleSquareShift N - (8 D - 12) (parallelExchange N + oppositeExchange N)) x²`. -/
theorem diagonalShift_const (hL : 3 ≤ L) (N : ℕ) (p : PlaquetteIndex L D) (x : ℝ) :
    diagonalShift N (fun _ ↦ -(x : ℂ)) p =
      (singleSquareShift N - (8 * D - 12) * (parallelExchange N + oppositeExchange N)) *
        x ^ 2 := by
  simp only [diagonalShift, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, sum_card_inter_links hL]
  ring

/-- The entries of the second-order matrix at `β_p = -x` for all `p`, with `x` real and `L ≥ 3`: one
value on the diagonal, one between the two orientations of a plaquette, and
`-squareExchange N i j · x² / a` between different plaquettes. -/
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

/-- At a uniform real coupling the second-order matrix does not change if both orientations are
reversed. -/
theorem glueballMatrix_flip (hL : 3 ≤ L) (N : ℕ) (a x : ℝ)
    (p : PlaquetteIndex L D) (s : Bool) (q : PlaquetteIndex L D) (s' : Bool) :
    glueballMatrix N a (fun _ ↦ -(x : ℂ)) (p, !s) (q, !s') =
      glueballMatrix N a (fun _ ↦ -(x : ℂ)) (p, s) (q, s') := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h := squareExchange_flipDir N (p, s) (q, s')
  simp only [flipDir] at h
  simp [glueballMatrix_const_neg hL, h]

end LGT.YangMills

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PairMinors

/-!
# A two-by-two minor restricted to zero diagonal variables

Let `F` be a polynomial in nine variables `X_IJ`, `I, J : Fin 3`, and let `off` set the three
diagonal variables `X_II` to zero. For two rows `i ≠ j` of the matrix of variables let
`M_ij = ∑_{a,b} (X_ia X_jb - X_ja X_ib) ∂_ia ∂_jb` (`minor i j`), which occurs in the action of the
annihilation operator `T_A` of a trivalent `SU(3)` vertex on the polynomials in its pairings. In the
vertex the variable `X_IJ` stands for a directed link from the leg `I` to the leg `J`.

For distinct `i, j, k` the restriction `off (M_ij F)` has two parts. Three terms preserve the degree
in every variable and involve only `off F` (`diagonalMinor i j k`). The other three contain the
restrictions of `∂_ii ∂_jj F`, `∂_ii F` and `∂_jj F`, where `∂_ii` is the derivative in a diagonal
variable (`normal i`).

## Main definitions

* `LGT.SU3Vertex.LoopChart.diagonalMinor`: the part that preserves the degree in every variable.

## Main results

* `LGT.SU3Vertex.LoopChart.off_minor`: the restriction of a minor.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}

/-- The operator `X_ia X_jb ∂_ia ∂_jb`, which for `(i, a) ≠ (j, b)` is the product of the degrees in
the two variables `X_ia` and `X_jb`. -/
def doubleCount (i j a b : Fin 3) (F : PairPoly) :=
  X (i, a) * X (j, b) * pderiv (i, a) (pderiv (j, b) F)

/-- The part of the minor `M_ij` that preserves the degree in every off-diagonal variable:
`n_ij n_ji + n_ij n_jk + n_ik n_ji`, with `n_ab` the degree in the variable `X_ab`, for distinct
`i, j, k`. -/
def diagonalMinor (i j k : Fin 3) (F : PairPoly) :=
  doubleCount i j j i F + doubleCount i j j k F + doubleCount i j k i F

/-- The restriction of the minor `M_ij F` to zero diagonal variables, for distinct `i, j, k`: the
diagonal part `diagonalMinor i j k` of the restriction of `F`, minus three terms with derivatives of
`F` in the diagonal variables. -/
theorem off_minor (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : PairPoly) :
    off (minor i j F) = diagonalMinor i j k (off F) -
      X (j, i) * X (i, j) * off (normal i (normal j F)) -
      X (j, i) * X (i, k) * pderiv (j, k) (off (normal i F)) -
      X (j, k) * X (i, j) * pderiv (i, k) (off (normal j F)) := by
  simp only [minor, sum_three hij hik hjk, map_add, map_mul, map_sub, off_X, hij, hik, hjk,
    hij.symm, ite_true, ite_false, zero_mul, mul_zero, sub_self, sub_zero, zero_sub,
    diagonalMinor, doubleCount, normal, d_off hij, d_off hik, d_off hjk, d_off hij.symm]
  rw [pderiv_comm (i, i) (j, k)]
  ring

/-- The restriction to zero diagonal variables of the degree in the row `i` of the matrix of
variables: the sum of the degrees in `X_ij` and `X_ik`. -/
theorem off_row (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : PairPoly) :
    off (rowOp 0 i i F) = X (i, j) * pderiv (i, j) (off F) +
      X (i, k) * pderiv (i, k) (off F) := by
  simp only [row_zero, sum_three hij hik hjk, map_add, map_mul, off_X, hij, hik, ite_true,
    ite_false, zero_mul, zero_add, d_off hij, d_off hik]

end LGT.SU3Vertex.LoopChart

end

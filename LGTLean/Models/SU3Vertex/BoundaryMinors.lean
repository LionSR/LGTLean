/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PairMinors

/-!
# Restricting a principal minor to the loop chart

Three terms preserve the link counts. The other three contain
the normal derivatives previously eliminated by the trace equation.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {i j k : Fin 3} {w : Bool × Fin 3 → ℕ} {t : ℕ} {F : PairPoly}

/-- Two ordinary link number operators. -/
def doubleCount (i j a b : Fin 3) (F : PairPoly) :=
  X (i, a) * X (j, b) * pderiv (i, a) (pderiv (j, b) F)

def diagonalMinor (i j k : Fin 3) (F : PairPoly) :=
  doubleCount i j j i F + doubleCount i j j k F + doubleCount i j k i F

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

theorem off_row (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : PairPoly) :
    off (rowOp 0 i i F) = X (i, j) * pderiv (i, j) (off F) +
      X (i, k) * pderiv (i, k) (off F) := by
  simp only [row_zero, sum_three hij hik hjk, map_add, map_mul, off_X, hij, hik, ite_true,
    ite_false, zero_mul, zero_add, d_off hij, d_off hik]

end LGT.SU3Vertex.LoopChart

end

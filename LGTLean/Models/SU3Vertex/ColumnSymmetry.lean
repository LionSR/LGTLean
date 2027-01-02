/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# The column sums are symmetric in the link quanta

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of
a trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive
kets, taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators
cleared. The chain has triples `X, Y` of link quanta for the two orientations of a closed circuit,
and the determinant creator of `A` occurs `t` times.

The sum of the absolute values of a column of `M_s` is the polynomial `m_s(X, Y, t)`
(`colMass s X Y t`).

## Main results

For real `X, Y, t ≥ 0`:

* `LGT.SU3Vertex.LoopChart.colMass_symm`: `m_s(X, Y, t) = m_s(Y, X, t)`.
* `LGT.SU3Vertex.LoopChart.colMass_interchange`: `m_s` does not change if two neighbouring entries
  of `X` are interchanged.

So `m_s` is invariant under independent permutations of the entries of `X` and of `Y`, unlike the
denominator `unitScale`, which is invariant under joint permutations only.

The difference of the two sides is an expression in the seven variables. The test `Expr.check`, run
in the kernel, shows that its coefficients are nonnegative, so that one side is at most the other.
Applied to the interchanged arguments it gives the equality.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- The triple with the entries `1, 2` interchanged (`b = true`) or the entries `0, 1` interchanged
(`b = false`). -/
def interchange {R : Type*} (b : Bool) (x : Fin 3 → R) :=
  if b then ![x 0, x 2, x 1] else ![x 1, x 0, x 2]

/-- Interchanging the same two entries twice gives back the triple. -/
theorem interchange_twice {R : Type*} (b : Bool) (x : Fin 3 → R) :
    interchange b (interchange b x) = x := by
  funext i
  cases b <;> fin_cases i <;> rfl

/-- Interchanging entries preserves nonnegativity. -/
theorem interchange_nonneg (b : Bool) {x : Fin 3 → ℝ} (hx : 0 ≤ x) :
    0 ≤ interchange b x := by
  intro i
  cases b <;> fin_cases i <;> first | exact hx 0 | exact hx 1 | exact hx 2

/-- The difference `m_s(x, y, t) - m_s(y, x, t)` for `reverse = true`, and `m_s(x, y, t)` minus its
value after an interchange of two entries of `x` for `reverse = false`. -/
def permDifference {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (s reverse b : Bool) (x y : Fin 3 → R) (t : R) :=
  colMass s x y t - if reverse then colMass s y x t else colMass s (interchange b x) y t

/-- The differences `permDifference` have no negative coefficients. -/
theorem permDifference_check (s reverse b : Bool) :
    (permDifference s reverse b inputX inputY inputT).check 28 = true := by
  cases reverse <;> cases s <;> cases b <;> decide +kernel

variable (s b : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

/-- The differences `permDifference` are nonnegative for `x, y, t ≥ 0`. -/
theorem permDifference_nonneg (reverse : Bool) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ permDifference s reverse b x y t := by
  have he : (permDifference s reverse b inputX inputY inputT).value (inputs x y t) =
      permDifference s reverse b x y t := by
    cases reverse <;> cases s <;> cases b <;> rfl
  rw [← he]
  exact Expr.nonneg _ (permDifference_check s reverse b) _ (inputs_nonneg hx hy ht)

/-- The column sum is symmetric: `m_s(x, y, t) = m_s(y, x, t)` for `x, y, t ≥ 0`. -/
theorem colMass_symm (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    colMass s x y t = colMass s y x t := by
  apply le_antisymm
  · exact sub_nonneg.mp (permDifference_nonneg s false true hy hx ht)
  · exact sub_nonneg.mp (permDifference_nonneg s false true hx hy ht)

/-- The column sum does not change if two neighbouring entries of `x` are interchanged. -/
theorem colMass_interchange (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    colMass s (interchange b x) y t = colMass s x y t := by
  apply le_antisymm
  · exact sub_nonneg.mp (permDifference_nonneg s b false hx hy ht)
  · have h := permDifference_nonneg s b false (interchange_nonneg b hx) hy ht
    rw [permDifference, ite_eq_right (by decide), interchange_twice] at h
    exact sub_nonneg.mp h

end LGT.SU3Vertex.LoopChart

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LongBounds

/-!
# Polynomials for the column sums

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of
a trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive
kets, taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators
cleared. The chain has triples `X, Y` of link quanta for the two orientations of a closed circuit,
and the determinant creator of `A` occurs `t` times.

Every column of `M_s` has the diagonal entry `d_s(X, Y)` (`siteValue`), the entries
`-V(X) p_s(X, Y)` and `-V(X) V(X - 1)` in the two rows before, and `-V(Y) p_s(Y, X)` and
`-V(Y) V(Y - 1)` in the two rows after, with `p_s = edgeValue s` and `V(X) = X₀ X₁ X₂`. This file
defines the polynomials in `X, Y ∈ R³` and `t` that are used to bound the column sums.

## Main definitions

* `LGT.SU3Vertex.LoopChart.unitScale`: `H = ∏_i (t + 3 + Σ_{k ≠ i} (X_k + Y_k))`.
* `LGT.SU3Vertex.LoopChart.colMass`: the sum `m_s` of the absolute values of a column of `M_s`.
* `LGT.SU3Vertex.LoopChart.tilt`: `α_A = Z + t` and `α_B = Z + 4t`, where
  `Z = 3 + Σ_i (X_i + Y_i)`.
* `LGT.SU3Vertex.LoopChart.colSlack`: `H² α_{s'} - 4 α_s m_s`, with `s'` the other species. It is
  nonnegative for `X, Y, t ≥ 0`, by `colMass_bound`.

The expressions `inputX`, `inputY`, `inputT` are the seven variables `X₀, X₁, X₂, Y₀, Y₁, Y₂, t` in
the language `ManyBody.PolynomialCertificate.Expr`, in which the signs of coefficients are tested,
and `inputs X Y t` is the corresponding point of `ℝ⁷`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- The variables with the numbers `0, 1, 2`, which stand for `X`. -/
def inputX : Fin 3 → Expr 7 := ![.var 0, .var 1, .var 2]
/-- The variables with the numbers `3, 4, 5`, which stand for `Y`. -/
def inputY : Fin 3 → Expr 7 := ![.var 3, .var 4, .var 5]
/-- The variable with the number `6`, which stands for the excess `t`. -/
def inputT : Expr 7 := .var 6

/-- The point `(x₀, x₁, x₂, y₀, y₁, y₂, t)` of `ℝ⁷`. -/
def inputs (x y : Fin 3 → ℝ) (t : ℝ) : Fin 7 → ℝ := ![x 0, x 1, x 2, y 0, y 1, y 2, t]

theorem inputs_nonneg {x y : Fin 3 → ℝ} {t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (i : Fin 7) : 0 ≤ inputs x y t i := by
  fin_cases i
  · exact hx 0
  · exact hx 1
  · exact hx 2
  · exact hy 0
  · exact hy 1
  · exact hy 2
  · exact ht

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

/-- The product `∏_i (t + 3 + Σ_{k ≠ i} (x_k + y_k))`. It is the common denominator of the matrix
of `T_B T_B†`, and it is the unit for the estimates of both matrices. -/
def unitScale := volume (factors x y (t + 2))

/-- The sum of the absolute values of a column of `M_s`:
`d_s(x, y) + V(x) (p_s(x, y) + V(x - 1)) + V(y) (p_s(y, x) + V(y - 1))`. At the ends of a chain the
terms of the absent rows vanish. -/
def colMass :=
  siteValue s x y t + volume x * (edgeValue s x y t + volume (x - 1)) +
    volume y * (edgeValue s y x t + volume (y - 1))

/-- The weight `3 + Σ_i (x_i + y_i) + t` for the species `A`, and `3 + Σ_i (x_i + y_i) + 4t` for
`B`. It is the same for all columns of a chain. -/
def tilt :=
  x 0 + x 1 + x 2 + y 0 + y 1 + y 2 + (2 + 1 : R) + if s then (2 + 2 : R) * t else t

/-- The difference `H² α_{s'} - 4 α_s m_s` of the two sides of the column estimate, where `s'` is
the species other than `s`, `α = tilt`, `m = colMass` and `H = unitScale`. -/
def colSlack :=
  unitScale x y t * unitScale x y t * tilt (!s) x y t -
    (2 + 2 : R) * tilt s x y t * colMass s x y t

end LGT.SU3Vertex.LoopChart

end

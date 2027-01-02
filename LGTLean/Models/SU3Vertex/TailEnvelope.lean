/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingChambers
import LGTLean.Net.PolynomialCertificate.Substitution

/-!
# Polynomials that bound the column sums of a chain

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of a
trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive kets,
taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators cleared. The
chain has triples `X, Y` of link quanta for the two orientations of a closed circuit, and the
determinant creator of `A` occurs `t` times for `M_A` and `t + 1` times for `M_B`.

Let `m_s(X, Y, t)` be the sum of the absolute values of a column of `M_s` (`colMass`). The triples
of the columns are `X = (i, i + A, i + A + B)` and `Y = (j, j + C, j + C + D)`, where `i + j = n`
is fixed and `A, B, C, D ≥ 0` are the same for all columns. They are linear functions `gapA`, …,
`gapD` of parameters `z_0, …, z_3 ≥ 0`, in one of three cases (`Chamber`), and `z_6 = t`.

## Main definitions

All are polynomials with integer coefficients; only definitions are given here.

* `LGT.SU3Vertex.LoopChart.Shooting.wholeValue`: a bound for `m_s` of all columns, in terms of the
  gaps, `n` and `t`. If `A ≤ C`, it is the value of `m_s` at the end `i = 0`. Otherwise the value
  at the other end is added, and the terms that are counted twice are removed by setting parameters
  to zero. The bound is `whole_column`.
* `LGT.SU3Vertex.LoopChart.Shooting.tailEnvelope`: a common bound for `m_A` and `m_B` of all
  columns from a given one to the end `j = 0`. It is built in the same way from the values at the
  given column and at the end.
* `LGT.SU3Vertex.LoopChart.Shooting.envelope`: the bound `tailEnvelope` for the column with
  `i = z_4 + 1` and `j = z_5 + 2`, as in `left` and `right`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

/-- The column sum `m_s` at the triples `left c z + r` and `right c z - r`, that is, `r` columns
after the one with the parameters `z`. -/
def massAt {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (c : Chamber) (s : Bool) (z : Fin 7 → R) (r : R) : R :=
  colMass s (left c z + fun _ ↦ r) (right c z - fun _ ↦ r) (z 6)

/-- The triple `(i, i + A, i + A + B)` with the gaps of the parameters `z`. -/
def wholeLeft {R : Type*} [Add R] [Mul R] [OfNat R 2] (c : Chamber) (z : Fin 7 → R) (i : R) :=
  ![i, i + gapA c z, i + gapA c z + gapB c z]

/-- The triple `(j, j + C, j + C + D)` with the gaps of the parameters `z`. -/
def wholeRight {R : Type*} [Add R] [Mul R] [OfNat R 2] (c : Chamber) (z : Fin 7 → R) (j : R) :=
  ![j, j + gapC c z, j + gapC c z + gapD c z]

/-- The column sum `m_s` at the triples `(i, i + A, i + A + B)` and `(j, j + C, j + C + D)`. -/
def wholeMass {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (c : Chamber) (s : Bool) (z : Fin 7 → R) (i j : R) :=
  colMass s (wholeLeft c z i) (wholeRight c z j) (z 6)

/-- The bound for the column sums of `M_s` on the whole chain, as an expression whose variables `0`
to `3` are the parameters of the gaps, `4` is the length `n`, and `6` is `t`. In the cases `both`
and `last` it is the value at the end `i = 0`. In the case `first` the value at the end `j = 0` is
added, and the values with `z_2 = 0` and with `z_3 = 0` are subtracted, with a correction for
both. -/
def fullEnvelope (c : Chamber) (s : Bool) :=
  let z : Fin 7 → Expr 7 := Expr.var
  let e (x : Fin 7 → Expr 7) := wholeMass c s x (.lit 0) (.var 4)
  let f (x : Fin 7 → Expr 7) := wholeMass c s x (.var 4) (.lit 0)
  let u := ![z 0, z 1, Expr.lit 0, z 3, z 4, z 5, z 6]
  let v := ![z 0, z 1, z 2, Expr.lit 0, z 4, z 5, z 6]
  let w := ![z 0, z 1, Expr.lit 0, Expr.lit 0, z 4, z 5, z 6]
  match c with
  | .both | .last => e z
  | .first => e z + f z - f u - e v + e w

/-- The values of the variables of `fullEnvelope`: the gap parameters, the length `n` in the places
`4` and `5`, and `t`. -/
def fullInputs {R : Type*} (z : Fin 7 → R) (n : R) : Fin 7 → R :=
  ![z 0, z 1, z 2, z 3, n, n, z 6]

/-- The bound `fullEnvelope` with the expression `n` substituted for the length. -/
def whole (c : Chamber) (s : Bool) (n : Expr 7) :=
  (fullEnvelope c s).bind (fullInputs Expr.var n)

/-- The value of the bound `fullEnvelope` at the gap parameters and `t` of `z`, for the length
`n`. -/
def wholeValue (c : Chamber) (s : Bool) (z : Fin 7 → ℝ) (n : ℝ) :=
  (fullEnvelope c s).value (fullInputs z n)

/-- The value of the expression `whole c s n` is `wholeValue` at the value of `n`. -/
theorem whole_value (c : Chamber) (s : Bool) (z : Fin 7 → ℝ) (n : Expr 7) :
    (whole c s n).value z = wholeValue c s z (n.value z) := by
  rw [whole, Expr.value_bind, wholeValue]
  apply congrArg ((fullEnvelope c s).value)
  funext i
  fin_cases i <;> rfl

/-- The column sum of `M_A` plus the difference of the column sums of `M_B` and `M_A` at
`t = 0`. -/
private def joint (c : Chamber) (z : Fin 7 → Expr 7) (i j : Expr 7) :=
  let z₀ := ![z 0, z 1, z 2, z 3, z 4, z 5, Expr.lit 0]
  wholeMass c false z i j + wholeMass c true z₀ i j - wholeMass c false z₀ i j

/-- A bound for the column sums of both matrices for all columns from the one with `i = z_4`,
`j = z_5` to the end `j = 0`, as an expression in `z`. It is the sum of the values of `joint` at
the given column and at the end, minus values with some gap parameters set to zero that are counted
twice. -/
def tailEnvelope (c : Chamber) :=
  let z : Fin 7 → Expr 7 := Expr.var
  let i := z 4
  let j := z 5
  let w := ![z 0, z 1, Expr.lit 0, Expr.lit 0, i, j, z 6]
  let adjust (u v : Fin 7 → Expr 7) :=
    joint c z i j + joint c z (i + j) (.lit 0) - joint c v i j -
      joint c u j (.lit 0) + joint c w j (.lit 0)
  match c with
  | .both | .last => adjust z w
  | .first =>
    adjust ![z 0, z 1, Expr.lit 0, z 3, i, j, z 6] ![z 0, z 1, z 2, Expr.lit 0, i, j, z 6]

/-- The values of the variables of `tailEnvelope`: the gap parameters and `t` of `z`, and the
distances `i` and `j` to the two ends. -/
def tailInputs {R : Type*} (z : Fin 7 → R) (i j : R) : Fin 7 → R :=
  ![z 0, z 1, z 2, z 3, i, j, z 6]

/-- The bound `tailEnvelope` at the distances `i = z_4 + 1` and `j = z_5 + 2` of the triples
`left c z` and `right c z`. -/
def envelope (c : Chamber) :=
  (tailEnvelope c).bind (tailInputs Expr.var (.var 4 + 1) (.var 5 + 2))

end LGT.SU3Vertex.LoopChart.Shooting

end

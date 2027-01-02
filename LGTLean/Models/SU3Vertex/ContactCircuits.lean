/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailEnvelope
import LGTLean.Models.SU3Vertex.ContactCoefficients
import LGTLean.Models.SU3Vertex.ContactMultipliers

/-!
# The polynomial inequality between the bounds at a first zero

## Setting

Consider a column `i` of the two five-diagonal matrices `M_A`, `M_B` of a chain of naive kets of
the trivalent `SU(3)` vertex. The triples of this column are `left c z` and `right c z`, in one of
three cases `c : Chamber`, with parameters `z ∈ ℝ⁷`, `z ≥ 0`; the length of the chain is
`n = z_4 + z_5 + 3` and `t = z_6`. Suppose that, in a deformation of the eigenvalue equation
`M_A M_B v = σ² v`, a solution has its first zero next to this column, in the component for the
species `s`. Then the square `r` of the coupling satisfies `L < r`, and `U ≤ r` if `s = B`, with
`16 L = firstBound` and `16 U = secondBound`. Moreover `r ≤ W`, the product of the bounds
`wholeValue` for the column sums of `M_A` and `M_B`. Let `F` be the bound `envelope` for the column
sums from column `i` on, and `a, b, S, d` the weights of `ContactMultipliers.lean`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.Shooting.lower`: `16 L (a + S) + 16 U (b + d)`, without the second term
  for `s = A`.
* `LGT.SU3Vertex.LoopChart.Shooting.upper`: `16 W (a + b) + 80 F² (S + d)`.
* `LGT.SU3Vertex.LoopChart.Shooting.Checked`: the tests that show that every coefficient of `upper`
  is at most the corresponding coefficient of `lower`.

Both are products and sums of polynomials of degree at most six (`Circuit`), which are multiplied
after encoding each polynomial as one integer, without an expansion.

## Main results

* `LGT.SU3Vertex.LoopChart.Shooting.Checked.bound`: if the tests succeed, then `upper ≤ lower` for
  all `z ≥ 0`. It follows that `5 F² < r`. The six tests are evaluated in `ContactChecks.lean`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

variable (c : Chamber) (s : Bool)

/-- `16 L`, sixteen times the first lower bound, as a product of two polynomials of degree at most
six. -/
def primary : Circuit 7 :=
  let x := left c Expr.var
  let y := right c Expr.var
  let t := Expr.var 6
  Circuit.of (diagonalTest s x y t) * Circuit.of (siteValue s x y t) * Circuit.lit 16

/-- `16 U`, sixteen times the second lower bound, for the species `B`. -/
def secondary : Circuit 7 :=
  let x := left c Expr.var
  let y := right c Expr.var
  let t := Expr.var 6
  Circuit.of (edgePair true x y t) * Circuit.of (remainder true x y t) * Circuit.lit 6 +
    Circuit.of (sumTest true x y t) * Circuit.of (reserve true x y t)

/-- The weight `a` as an expression in the parameters. -/
def aPoly : Expr 7 := weightA Expr.lit s (spanSize Expr.var) (.var 6)
/-- The weight `b` as an expression in the parameters. -/
def bPoly : Expr 7 := weightB Expr.lit s (.var 6)
/-- The weight `S = 2A + B + 2C + D` as an expression in the parameters. -/
def cPoly : Expr 7 := skew c Expr.var
/-- The weight `d` as an expression in the parameters. -/
def dPoly : Expr 7 := weightD Expr.lit s (skew c Expr.var)

/-- `16 L (a + S) + 16 U (b + d)` for the species `B` and `16 L (a + S)` for `A`. -/
def lower : Circuit 7 :=
  primary c s * Circuit.of (aPoly s + cPoly c) +
    if s then secondary c * Circuit.of (bPoly s + dPoly c s) else .lit 0

/-- `16 W (a + b) + 80 F² (S + d)`, where `W` is the product of the column bounds of the two
matrices on the whole chain and `F` the column bound from the given column on. -/
def upper : Circuit 7 :=
  let m := Circuit.of (whole c false (spanSize Expr.var)) *
    Circuit.of (whole c true (spanSize Expr.var)) * Circuit.lit 16
  let g := Circuit.of (envelope c)
  m * Circuit.of (aPoly s + bPoly s) +
    g * g * Circuit.lit 80 * Circuit.of (cPoly c + dPoly c s)

/-- The three tests in the kernel for the case `c` and the species `s`. -/
structure Checked : Prop where
  /-- The factors of `lower` have nonnegative coefficients, and degree and size fit the plan. -/
  small : (lower c s).ready plan = true
  /-- The factors of `upper` have nonnegative coefficients, and degree and size fit the plan. -/
  large : (upper c s).ready plan = true
  /-- Every coefficient of `upper` is at most that of `lower`. -/
  comparison : (upper c s).check plan (lower c s) = true

/-- If the tests succeed, then `upper c s ≤ lower c s` at all nonnegative parameters. -/
theorem Checked.bound {c : Chamber} {s : Bool} (h : Checked c s)
    {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i) :
    (upper c s).value z ≤ (lower c s).value z :=
  Circuit.le plan_good h.large h.small h.comparison z hz

end LGT.SU3Vertex.LoopChart.Shooting

end

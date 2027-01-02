/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial identities for a tridiagonal solution of a double commutator relation

Let `H` be a tridiagonal matrix, with rows indexed by real numbers `x` in steps of one, with the
diagonal `d x = -2 x³ - D x`, and with the product `W (x + 1/2)` of the two entries between `x` and
`x + 1`, where `W y = y⁶ + (D - (u² + 2)/4) y⁴ - b y³ + C y² + E y + F` with real parameters. So the
six roots of `W` have the sum zero. Let `Y` be tridiagonal with the diagonal
`g x = x d x + (u² - 1)/2 x² + b x` and with entries beside the diagonal that are those of `H` times
`up x = x + (1 + u)/2` from `x` to `x + 1` and `down x = x - (1 + u)/2` from `x` to `x - 1`. Then

`[H, [H, Y]] = 6 Y² + p H² + a Y + v H + f`

with the constants given below. This file proves the polynomial identities in `x` that express this
relation for the entries at distance two, one and zero from the diagonal; the sums over the
intermediate rows are written out, and the passage to finite matrices is not made here.

The family is suggested by the tridiagonal realisations in arXiv:2110.03521v1, equations
(64a)–(64b), and the relation is the double commutator (51b) there, with the coordinate centred at
the mean of the six roots. The sign of the second matrix is reversed, and both matrices can differ
from the missing labels by scalars.

## Main definitions

* `ManyBody.CommutingPencil.Sextic`: the six parameters; the polynomials are functions of them.

## Main results

* `ManyBody.CommutingPencil.Sextic.second_up`, `second_down`: the entries at distance two.
* `ManyBody.CommutingPencil.Sextic.first_up`, `first_down`: the entries at distance one.
* `ManyBody.CommutingPencil.Sextic.central`: the diagonal entries.
-/

noncomputable section

namespace ManyBody.CommutingPencil

/-- The parameters of the sextic polynomial `W y = y⁶ + (D - (u² + 2)/4) y⁴ - b y³ + C y² + E y + F`
and of the two tridiagonal matrices. -/
structure Sextic where
  /-- The coefficient of the diagonal `-2 x³ - D x` of `H`. -/
  D : ℝ
  /-- The parameter in the ratios `x ± (1 + u)/2` of the entries of `Y` and `H` beside the diagonal.
  -/
  u : ℝ
  /-- Minus the cubic coefficient of `W`, and the linear coefficient of the diagonal of `Y`. -/
  b : ℝ
  /-- The quadratic coefficient of `W`. -/
  C : ℝ
  /-- The linear coefficient of `W`. -/
  E : ℝ
  /-- The constant coefficient of `W`. -/
  F : ℝ

namespace Sextic

variable (s : Sextic)

/-- The sextic `W y = y⁶ + (D - (u² + 2)/4) y⁴ - b y³ + C y² + E y + F`; the product of the two
entries of `H` between `x` and `x + 1` is `W (x + 1/2)`. -/
def W (y : ℝ) : ℝ :=
  y ^ 6 + (s.D - (s.u ^ 2 + 2) / 4) * y ^ 4 - s.b * y ^ 3 + s.C * y ^ 2 + s.E * y + s.F

/-- The diagonal `-2 x³ - D x` of `H`. -/
def d (x : ℝ) : ℝ := -2 * x ^ 3 - s.D * x

/-- The diagonal `x d(x) + (u² - 1)/2 x² + b x` of `Y`. -/
def g (x : ℝ) : ℝ := x * s.d x + (s.u ^ 2 - 1) / 2 * x ^ 2 + s.b * x

/-- The ratio `x + (1 + u)/2` of the entries of `Y` and `H` from `x` to `x + 1`. -/
def up (x : ℝ) : ℝ := x + (1 + s.u) / 2

/-- The ratio `x - (1 + u)/2` of the entries of `Y` and `H` from `x` to `x - 1`. -/
def down (x : ℝ) : ℝ := x - (1 + s.u) / 2

/-- The coefficient of `H²` in the relation. -/
def p : ℝ := s.D - s.u ^ 2 / 2 + 5 / 2

/-- The coefficient of `Y` in the relation. -/
def a : ℝ := s.D ^ 2 - s.u ^ 2 / 2 - 4 * s.C + 5 / 4

/-- The coefficient of `H` in the relation. -/
def v : ℝ := (s.D + 5 / 2) * s.b - 2 * s.E

/-- The coefficient of the identity in the relation. -/
def f : ℝ :=
  s.D * (s.u ^ 2 - 1) / 8 + (1 - s.u ^ 4) / 32 +
    (s.u ^ 2 - 1) * (s.C / 2 + 2 * s.F) + s.b ^ 2 / 2 - 2 * s.b * s.E

/-- The entry of `[H, Y]` from `x` to `x + 1`, divided by that of `H`. -/
def rise (x : ℝ) : ℝ := s.g x - s.g (x + 1) + s.up x * (s.d (x + 1) - s.d x)

/-- The entry of `[H, Y]` from `x` to `x - 1`, divided by that of `H`. -/
def fall (x : ℝ) : ℝ := s.g x - s.g (x - 1) + s.down x * (s.d (x - 1) - s.d x)

/-- The diagonal entry `u (W (x + 1/2) - W (x - 1/2))` of `[H, Y]`. -/
def centre (x : ℝ) : ℝ := s.u * (s.W (x + 1 / 2) - s.W (x - 1 / 2))

/-- The relation for the entries from `x` to `x + 2`, divided by the two entries of `H` on the path.
-/
theorem second_up (x : ℝ) :
    s.rise x - s.rise (x + 1) - s.d (x + 2) + s.d x =
      6 * s.up x * s.up (x + 1) + s.p := by
  unfold rise up g p d
  ring

/-- The relation for the entries from `x` to `x - 2`, divided by the two entries of `H` on the path.
-/
theorem second_down (x : ℝ) :
    s.fall x - s.fall (x - 1) + s.d (x - 2) - s.d x =
      6 * s.down x * s.down (x - 1) + s.p := by
  unfold fall down g p d
  ring

set_option maxHeartbeats 800000 in
-- Compare the two adjacent paths using the sextic at three edges.
/-- The relation for the entries from `x` to `x + 1`, divided by that of `H`. -/
theorem first_up (x : ℝ) :
    s.rise x * (s.d (x + 1) - s.d x) + s.centre x - s.centre (x + 1)
      - s.W (x + 3 / 2) + s.W (x - 1 / 2) =
      6 * s.up x * (s.g x + s.g (x + 1)) + s.p * (s.d x + s.d (x + 1)) +
        s.a * s.up x + s.v := by
  unfold rise centre W up a v p g d
  ring

set_option maxHeartbeats 800000 in
-- Compare the paths on the opposite side.
/-- The relation for the entries from `x` to `x - 1`, divided by that of `H`. -/
theorem first_down (x : ℝ) :
    s.fall x * (s.d (x - 1) - s.d x) + s.centre x - s.centre (x - 1)
      + s.W (x - 3 / 2) - s.W (x + 1 / 2) =
      6 * s.down x * (s.g x + s.g (x - 1)) + s.p * (s.d x + s.d (x - 1)) +
        s.a * s.down x + s.v := by
  unfold fall centre W down a v p g d
  ring

set_option maxHeartbeats 1200000 in
-- The diagonal calculation includes products of degrees six and three.
/-- The relation for the diagonal entries at `x`. -/
theorem central (x : ℝ) :
    s.W (x + 1 / 2) * (s.rise x - s.fall (x + 1)) +
      s.W (x - 1 / 2) * (s.fall x - s.rise (x - 1)) =
      6 * (s.g x ^ 2 + s.up x * s.down (x + 1) * s.W (x + 1 / 2) +
        s.down x * s.up (x - 1) * s.W (x - 1 / 2)) +
      s.p * (s.d x ^ 2 + s.W (x + 1 / 2) + s.W (x - 1 / 2)) +
      s.a * s.g x + s.v * s.d x + s.f := by
  unfold rise fall f W up down a v p g d
  ring

end Sextic
end ManyBody.CommutingPencil

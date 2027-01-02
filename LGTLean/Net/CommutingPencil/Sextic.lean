/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# A cubic diagonal and a sextic edge product

The tridiagonal realisations in arXiv:2110.03521v1, equations (64a)–(64b),
suggest centring the coordinate at the mean of the six roots of the edge
product. We give polynomial identities for the double commutator (51b)
in these coordinates. The sign of the second matrix is reversed, and both
matrices can differ from the missing labels by scalars.

For a tridiagonal matrix `H` write `d x` for its diagonal at `x`. On the edge
from `x` to `x+1` let the two entries have product `W (x+1/2)`. The matrix `Y`
has diagonal `g x` and its two entries divided by those of `H` are affine
with slope one. Sections below compare the bands of `[H,[H,Y]]` at distance
two, one and zero. The passage to finite matrices is separate.
-/

noncomputable section

namespace ManyBody.CommutingPencil

/-- The diagonal coefficient `D` and the difference of edge ratios `u` determine the
quartic coefficient of the sextic, and `b` determines its cubic coefficient. -/
structure Sextic where
  D : ℝ
  u : ℝ
  b : ℝ
  C : ℝ
  E : ℝ
  F : ℝ

namespace Sextic

variable (s : Sextic)

def W (y : ℝ) : ℝ :=
  y ^ 6 + (s.D - (s.u ^ 2 + 2) / 4) * y ^ 4 - s.b * y ^ 3 + s.C * y ^ 2 + s.E * y + s.F

def d (x : ℝ) : ℝ := -2 * x ^ 3 - s.D * x

def g (x : ℝ) : ℝ := x * s.d x + (s.u ^ 2 - 1) / 2 * x ^ 2 + s.b * x

def up (x : ℝ) : ℝ := x + (1 + s.u) / 2

def down (x : ℝ) : ℝ := x - (1 + s.u) / 2

def p : ℝ := s.D - s.u ^ 2 / 2 + 5 / 2

def a : ℝ := s.D ^ 2 - s.u ^ 2 / 2 - 4 * s.C + 5 / 4

def v : ℝ := (s.D + 5 / 2) * s.b - 2 * s.E

def f : ℝ :=
  s.D * (s.u ^ 2 - 1) / 8 + (1 - s.u ^ 4) / 32 +
    (s.u ^ 2 - 1) * (s.C / 2 + 2 * s.F) + s.b ^ 2 / 2 - 2 * s.b * s.E

/-- The entries of the first commutator at displacement one, divided by
the corresponding entries of `H`. -/
def rise (x : ℝ) : ℝ := s.g x - s.g (x + 1) + s.up x * (s.d (x + 1) - s.d x)

def fall (x : ℝ) : ℝ := s.g x - s.g (x - 1) + s.down x * (s.d (x - 1) - s.d x)

def centre (x : ℝ) : ℝ := s.u * (s.W (x + 1 / 2) - s.W (x - 1 / 2))

theorem second_up (x : ℝ) :
    s.rise x - s.rise (x + 1) - s.d (x + 2) + s.d x =
      6 * s.up x * s.up (x + 1) + s.p := by
  unfold rise up g p d
  ring

theorem second_down (x : ℝ) :
    s.fall x - s.fall (x - 1) + s.d (x - 2) - s.d x =
      6 * s.down x * s.down (x - 1) + s.p := by
  unfold fall down g p d
  ring

set_option maxHeartbeats 800000 in
-- Compare the two adjacent paths using the sextic at three edges.
theorem first_up (x : ℝ) :
    s.rise x * (s.d (x + 1) - s.d x) + s.centre x - s.centre (x + 1)
      - s.W (x + 3 / 2) + s.W (x - 1 / 2) =
      6 * s.up x * (s.g x + s.g (x + 1)) + s.p * (s.d x + s.d (x + 1)) +
        s.a * s.up x + s.v := by
  unfold rise centre W up a v p g d
  ring

set_option maxHeartbeats 800000 in
-- Compare the paths on the opposite side.
theorem first_down (x : ℝ) :
    s.fall x * (s.d (x - 1) - s.d x) + s.centre x - s.centre (x - 1)
      + s.W (x - 3 / 2) - s.W (x + 1 / 2) =
      6 * s.down x * (s.g x + s.g (x - 1)) + s.p * (s.d x + s.d (x - 1)) +
        s.a * s.down x + s.v := by
  unfold fall centre W down a v p g d
  ring

set_option maxHeartbeats 1200000 in
-- The diagonal calculation includes products of degrees six and three.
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

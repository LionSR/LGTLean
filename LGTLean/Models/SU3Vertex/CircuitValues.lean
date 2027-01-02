/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactCircuits

/-!
# The two sides of the inequality at a first zero, as real numbers

## Setting

The polynomials `lower c s` and `upper c s` of `ContactCircuits.lean` are formal expressions in
seven parameters `z`. The parameters describe a column of the five-diagonal matrices `M_A`, `M_B`
of a chain of naive kets of the trivalent `SU(3)` vertex, with the triples `X = left c z`,
`Y = right c z` in one of the three cases `c : Chamber`, the length `n = spanSize z`, and the
excess `t = z_6`. This file computes their values.

## Main results

Let `a, b, d` be the weights `weightA`, `weightB`, `weightD`, and `S = skew c z`.

* `LGT.SU3Vertex.LoopChart.Shooting.lower_value`: the value of `lower c s` is
  `firstBound s X Y t · (a + S)`, plus `secondBound X Y t · (b + d)` if `s` is the species `B`.
* `LGT.SU3Vertex.LoopChart.Shooting.upper_value`: the value of `upper c s` is
  `16 W (a + b) + 80 F² (S + d)`, where `W = fullBound c z` and `F` is the value of `envelope c`.

With `Checked.bound` they give an inequality between real numbers. The weights appear as values of
`aPoly`, `bPoly`, `cPoly`, `dPoly`, which are computed in `a_value`, `b_value`, `c_value`,
`d_value`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

variable (c : Chamber) (s : Bool) (z : Fin 7 → ℝ)

/-- The value of `primary c s` is `firstBound s X Y t` at the triples `X = left c z`,
`Y = right c z`. -/
theorem primary_value :
    (primary c s).value z = firstBound s (left c z) (right c z) (z 6) := by
  rw [firstBound, mul_comm]
  cases c <;> cases s <;> rfl

/-- The value of `secondary c` is `secondBound X Y t` at the triples `X = left c z`,
`Y = right c z`. -/
theorem secondary_value :
    (secondary c).value z = secondBound (left c z) (right c z) (z 6) := by
  rw [secondBound, mul_comm 6]
  cases c <;> rfl

/-- The value of `aPoly s` is the weight `a`. -/
theorem a_value : (aPoly s).value z =
    weightA natReal s (spanSize z) (z 6) := by cases s <;> rfl
/-- The value of `bPoly s` is the weight `b`. -/
theorem b_value : (bPoly s).value z =
    weightB natReal s (z 6) := by cases s <;> rfl
/-- The value of `cPoly c` is `S = skew c z`. -/
theorem c_value : (cPoly c).value z =
    skew c z := by cases c <;> rfl
/-- The value of `dPoly c s` is the weight `d`. -/
theorem d_value : (dPoly c s).value z =
    weightD natReal s (skew c z) := by cases c <;> cases s <;> rfl

/-- The value of a sum of expressions is the sum of the values. -/
theorem add_of (a b : Expr 7) : (Circuit.of (a + b)).value z = a.value z + b.value z := rfl

/-- The value of `lower c s` is `firstBound s X Y t · (a + S)`, plus `secondBound X Y t · (b + d)`
if `s` is the species `B`. -/
theorem lower_value :
    (lower c s).value z =
      firstBound s (left c z) (right c z) (z 6) * ((aPoly s).value z + (cPoly c).value z) +
      if s then secondBound (left c z) (right c z) (z 6) *
        ((bPoly s).value z + (dPoly c s).value z) else 0 := by
  rw [← primary_value, ← secondary_value, ← add_of, ← add_of]
  cases s <;> rfl

/-- The product `W` of the column bounds of `M_A` and `M_B` on the whole chain. It bounds the
square of the coupling from above. -/
def fullBound := wholeValue c false z (spanSize z) * wholeValue c true z (spanSize z)

/-- The value of `upper c s` is `16 W (a + b) + 80 F² (S + d)`, with `W = fullBound c z` and the
value `F` of `envelope c`. -/
theorem upper_value :
    (upper c s).value z =
      16 * fullBound c z * ((aPoly s).value z + (bPoly s).value z) +
      80 * (envelope c).value z ^ 2 * ((cPoly c).value z + (dPoly c s).value z) := by
  rw [fullBound, mul_comm 16, mul_comm 80, sq, ← add_of, ← add_of]
  have h (s : Bool) : wholeValue c s z (spanSize z) =
      (whole c s (spanSize Expr.var)).value z := by rw [whole_value]; rfl
  rw [h, h]
  rfl

end LGT.SU3Vertex.LoopChart.Shooting

end

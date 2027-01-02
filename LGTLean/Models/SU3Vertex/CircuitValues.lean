/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactCircuits

/-!
# Reading the certificate as an inequality over the reals

The envelope need not appear in expanded form. Only its value
and its domination of the column sums are used.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

variable (c : Chamber) (s : Bool) (z : Fin 7 → ℝ)

theorem primary_value :
    (primary c s).value z = firstBound s (left c z) (right c z) (z 6) := by
  rw [firstBound, mul_comm]
  cases c <;> cases s <;> rfl

theorem secondary_value :
    (secondary c).value z = secondBound (left c z) (right c z) (z 6) := by
  rw [secondBound, mul_comm 6]
  cases c <;> rfl

theorem a_value : (aPoly s).value z =
    weightA natReal s (spanSize z) (z 6) := by cases s <;> rfl
theorem b_value : (bPoly s).value z =
    weightB natReal s (z 6) := by cases s <;> rfl
theorem c_value : (cPoly c).value z =
    skew c z := by cases c <;> rfl
theorem d_value : (dPoly c s).value z =
    weightD natReal s (skew c z) := by cases c <;> cases s <;> rfl

theorem add_of (a b : Expr 7) : (Circuit.of (a + b)).value z = a.value z + b.value z := rfl

theorem lower_value :
    (lower c s).value z =
      firstBound s (left c z) (right c z) (z 6) * ((aPoly s).value z + (cPoly c).value z) +
      if s then secondBound (left c z) (right c z) (z 6) *
        ((bPoly s).value z + (dPoly c s).value z) else 0 := by
  rw [← primary_value, ← secondary_value, ← add_of, ← add_of]
  cases s <;> rfl

def fullBound := wholeValue c false z (spanSize z) * wholeValue c true z (spanSize z)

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

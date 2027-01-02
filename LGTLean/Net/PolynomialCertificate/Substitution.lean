/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Packed

/-!
# Substitution in polynomial expressions

`e.bind z` is the expression obtained from `e : Expr n` by replacing the variable `i` with the
expression `z i`. Its value at `x` is the value of `e` at the point with coordinates
`(z i).value x` (`value_bind`). In this way one polynomial inequality can be tested on several
domains, each parametrized by nonnegative variables.
-/

open MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

namespace Expr

variable {n k : ℕ}

/-- The expression with each variable `i` replaced by `z i`. -/
def bind (z : Fin n → Expr k) : Expr n → Expr k
  | .lit u => .lit u
  | .var i => z i
  | .plus a b => a.bind z + b.bind z
  | .minus a b => a.bind z - b.bind z
  | .times a b => a.bind z * b.bind z

/-- The value of an expression after substitution is its value at the values of the substituted
expressions. -/
theorem value_bind {R : Type*} [CommRing R] (e : Expr n)
    (z : Fin n → Expr k) (x : Fin k → R) :
    (e.bind z).value x = e.value (fun i ↦ (z i).value x) := by
  induction e with
  | lit a | var a => rfl
  | plus a b ha hb =>
    exact congrArg₂ (· + ·) ha hb
  | minus a b ha hb =>
    exact congrArg₂ (· - ·) ha hb
  | times a b ha hb =>
    exact congrArg₂ (· * ·) ha hb

end Expr

end ManyBody.PolynomialCertificate

end

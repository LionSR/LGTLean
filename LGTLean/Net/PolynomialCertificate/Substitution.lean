/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Packed

/-!
# Substitution in coefficient certificates

A single upper polynomial can be used on multiple domains by
composing it with different changes of variables.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

namespace Expr

variable {n k : ℕ}

def bind (z : Fin n → Expr k) : Expr n → Expr k
  | .lit u => .lit u
  | .var i => z i
  | .plus a b => a.bind z + b.bind z
  | .minus a b => a.bind z - b.bind z
  | .times a b => a.bind z * b.bind z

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

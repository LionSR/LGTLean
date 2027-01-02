/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailEnvelope
import LGTLean.Models.SU3Vertex.ContactCoefficients
import LGTLean.Models.SU3Vertex.ContactMultipliers

/-!
# The two sides of the contact inequality

At contact the first two quantities are bounded above by sixteen
times the squared spectral parameter. A failure of tail decay makes
both quantities in the other circuit at least that large. Thus the
comparison rules out the simultaneous occurrence of both events.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

variable (c : Chamber) (s : Bool)

/-- Each factor of the quadratic estimates has degree at most six. -/
def primary : Circuit 7 :=
  let x := left c Expr.var
  let y := right c Expr.var
  let t := Expr.var 6
  Circuit.of (diagonalTest s x y t) * Circuit.of (siteValue s x y t) * Circuit.lit 16

def secondary : Circuit 7 :=
  let x := left c Expr.var
  let y := right c Expr.var
  let t := Expr.var 6
  Circuit.of (edgePair true x y t) * Circuit.of (remainder true x y t) * Circuit.lit 6 +
    Circuit.of (sumTest true x y t) * Circuit.of (reserve true x y t)

def aPoly : Expr 7 := weightA Expr.lit s (spanSize Expr.var) (.var 6)
def bPoly : Expr 7 := weightB Expr.lit s (.var 6)
def cPoly : Expr 7 := skew c Expr.var
def dPoly : Expr 7 := weightD Expr.lit s (skew c Expr.var)

/-- Lower bounds for the spectral parameter obtained at contact. -/
def lower : Circuit 7 :=
  primary c s * Circuit.of (aPoly s + cPoly c) +
    if s then secondary c * Circuit.of (bPoly s + dPoly c s) else .lit 0

/-- Upper bounds obtained from the global norm and the tail. -/
def upper : Circuit 7 :=
  let m := Circuit.of (whole c false (spanSize Expr.var)) *
    Circuit.of (whole c true (spanSize Expr.var)) * Circuit.lit 16
  let g := Circuit.of (envelope c)
  m * Circuit.of (aPoly s + bPoly s) +
    g * g * Circuit.lit 80 * Circuit.of (cPoly c + dPoly c s)

/-- The exact certificate to be checked on each chamber. -/
structure Checked : Prop where
  small : (lower c s).ready plan = true
  large : (upper c s).ready plan = true
  comparison : (upper c s).check plan (lower c s) = true

theorem Checked.bound {c : Chamber} {s : Bool} (h : Checked c s)
    {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i) :
    (upper c s).value z ≤ (lower c s).value z :=
  Circuit.le plan_good h.large h.small h.comparison z hz

end LGT.SU3Vertex.LoopChart.Shooting

end

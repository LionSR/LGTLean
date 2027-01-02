/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingChambers
import LGTLean.Net.PolynomialCertificate.Substitution

/-!
# Global and tail envelopes

Use an explicit combination of endpoint columns, evaluated with
selected gaps set to zero. The same six-degree expressions suffice
for all chain lengths and displacement values.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

/-- The column displaced by `r` from a contact window. -/
def massAt {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (c : Chamber) (s : Bool) (z : Fin 7 → R) (r : R) : R :=
  colMass s (left c z + fun _ ↦ r) (right c z - fun _ ↦ r) (z 6)

/-- Let the two free parameters in positions 4 and 5 be the distances
from each end. This also describes the endpoints themselves. -/
def wholeLeft {R : Type*} [Add R] [Mul R] [OfNat R 2] (c : Chamber) (z : Fin 7 → R) (i : R) :=
  ![i, i + gapA c z, i + gapA c z + gapB c z]

def wholeRight {R : Type*} [Add R] [Mul R] [OfNat R 2] (c : Chamber) (z : Fin 7 → R) (j : R) :=
  ![j, j + gapC c z, j + gapC c z + gapD c z]

def wholeMass {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (c : Chamber) (s : Bool) (z : Fin 7 → R) (i j : R) :=
  colMass s (wholeLeft c z i) (wholeRight c z j) (z 6)

/-- In the first two chambers the initial column is sufficient.
In the third, include the opposite endpoint and subtract the
two single-gap contributions that would be counted twice. -/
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

/-- The global envelope needs only the gaps, total length and excess. -/
def fullInputs {R : Type*} (z : Fin 7 → R) (n : R) : Fin 7 → R :=
  ![z 0, z 1, z 2, z 3, n, n, z 6]

def whole (c : Chamber) (s : Bool) (n : Expr 7) :=
  (fullEnvelope c s).bind (fullInputs Expr.var n)

def wholeValue (c : Chamber) (s : Bool) (z : Fin 7 → ℝ) (n : ℝ) :=
  (fullEnvelope c s).value (fullInputs z n)

theorem whole_value (c : Chamber) (s : Bool) (z : Fin 7 → ℝ) (n : Expr 7) :
    (whole c s n).value z = wholeValue c s z (n.value z) := by
  rw [whole, Expr.value_bind, wholeValue]
  apply congrArg ((fullEnvelope c s).value)
  funext i
  fin_cases i <;> rfl

/-- Combine the active factor with the zero-excess difference.
This bounds the mass of either factor after the endpoint corrections. -/
private def joint (c : Chamber) (z : Fin 7 → Expr 7) (i j : Expr 7) :=
  let z₀ := ![z 0, z 1, z 2, z 3, z 4, z 5, Expr.lit 0]
  wholeMass c false z i j + wholeMass c true z₀ i j - wholeMass c false z₀ i j

/-- Sum the two endpoint bounds and subtract the overlap for the
balanced gaps. The first chamber with larger left gap requires the
same correction as for the full interval. -/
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

/-- Apply the suffix envelope to the distances in a contact window. -/
def tailInputs {R : Type*} (z : Fin 7 → R) (i j : R) : Fin 7 → R :=
  ![z 0, z 1, z 2, z 3, i, j, z 6]

def envelope (c : Chamber) :=
  (tailEnvelope c).bind (tailInputs Expr.var (.var 4 + 1) (.var 5 + 2))

end LGT.SU3Vertex.LoopChart.Shooting

end

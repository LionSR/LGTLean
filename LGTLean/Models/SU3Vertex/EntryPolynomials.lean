/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LongBounds

/-!
# Polynomial data for norm and energy estimates

The column bound will be applied to each factor separately. Both
are measured in units of the passive block denominator.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

def inputX : Fin 3 → Expr 7 := ![.var 0, .var 1, .var 2]
def inputY : Fin 3 → Expr 7 := ![.var 3, .var 4, .var 5]
def inputT : Expr 7 := .var 6

def inputs (x y : Fin 3 → ℝ) (t : ℝ) : Fin 7 → ℝ := ![x 0, x 1, x 2, y 0, y 1, y 2, t]

theorem inputs_nonneg {x y : Fin 3 → ℝ} {t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (i : Fin 7) : 0 ≤ inputs x y t i := by
  fin_cases i
  · exact hx 0
  · exact hx 1
  · exact hx 2
  · exact hy 0
  · exact hy 1
  · exact hy 2
  · exact ht

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

/-- The common normalization used on both blocks. -/
def unitScale := volume (factors x y (t + 2))

/-- Column sum of absolute values in the interior, expressed as a
polynomial. At the endpoints the absent terms vanish. -/
def colMass :=
  siteValue s x y t + volume x * (edgeValue s x y t + volume (x - 1)) +
    volume y * (edgeValue s y x t + volume (y - 1))

/-- A compensating factor common to every column of the chain. -/
def tilt :=
  x 0 + x 1 + x 2 + y 0 + y 1 + y 2 + (2 + 1 : R) + if s then (2 + 2 : R) * t else t

/-- The two choices of the tilt are interchanged on the opposite block. -/
def colSlack :=
  unitScale x y t * unitScale x y t * tilt (!s) x y t -
    (2 + 2 : R) * tilt s x y t * colMass s x y t

end LGT.SU3Vertex.LoopChart

end

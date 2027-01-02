/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ZeroRows

/-!
# Separate symmetric functions in the single descent

Let A = 3 + t + ∑(x+y). The expression for the inner slot
after adding V(x) and subtracting 2V(y) becomes divisible
by A+1. The remaining factor uses only the first two
elementary symmetric functions of each triple.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.FourTerm

variable {R : Type*} [CommRing R]

def second (x : Fin 3 → R) := x 0 * x 1 + x 1 * x 2 + x 2 * x 0

def faceTotal (x y : Fin 3 → R) (t : R) := perimeter x + perimeter y + t + 3

def intercept (x y : Fin 3 → R) (t : R) :=
  let A := faceTotal x y t
  (A + 1) * (A * (perimeter y + t + 4) + second x - second y + t + 3)

def decrement (x y : Fin 3 → R) (t : R) :=
  let A := faceTotal x y t
  (A + 1) * (A + 2 * t + 6)

/-- A denominator-free symmetric form of the nearest coefficient. -/
theorem symmetric_near (x y : Fin 3 → R) (t : R) :
    near (factors x y (t + 2)) (x + 1) y =
      intercept x y t - volume x + 2 * volume y := by
  simp [near, factors, intercept, faceTotal, perimeter, second, volume]
  ring

theorem edgeNear_symmetric (x y : Fin 3 → ℕ) (t : ℕ) :
    edgeNear x y t = intercept (counts x) (counts y) (t : R) -
      volume (counts x) + 2 * volume (counts y) := by
  simp only [edgeNear, rates, ite_true, symmetric_near]

theorem decrement_symm (x y : Fin 3 → R) (t : R) :
    decrement y x t = decrement x y t := by
  simp only [decrement, faceTotal, add_comm (perimeter y) (perimeter x)]

/-- Along a whole circuit the correction is exactly affine. -/
theorem intercept_shift (x y : Fin 3 → R) (t i : R) :
    intercept (x + fun _ ↦ i) (y - fun _ ↦ i) t =
      intercept x y t - decrement x y t * i := by
  simp only [intercept, faceTotal, perimeter, second, Pi.add_apply, Pi.sub_apply, decrement]
  ring

theorem volume_shift (x : Fin 3 → R) (i : R) :
    volume (x + fun _ ↦ i) = volume x + i * (i * (i + perimeter x) + second x) := by
  simp only [volume, perimeter, second, Pi.add_apply]
  ring

end LGT.SU3Vertex.LoopChart

end

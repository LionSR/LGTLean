/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ZeroRows

/-!
# The off-diagonal coefficient in elementary symmetric functions

## Setting

The matrix of the annihilator `T_B` on a chain of naive kets of the trivalent `SU(3)` vertex has
four entries in each row. Two of them are products of `V(x) = x₀ x₁ x₂` (`volume`) and the
coefficient `q(x, y) = edgeNear x y t`, where `x`, `y` are triples of link quanta and `t` is the
number of creators `T_A†`. This file writes `q` in the elementary symmetric functions
`S(x) = x₀ + x₁ + x₂` (`perimeter`), `P(x) = x₀x₁ + x₁x₂ + x₂x₀` (`second`) and `V(x)`. Put

    A = S(x) + S(y) + t + 3,   F(x, y) = (A + 1)(A (S(y) + t + 4) + P(x) - P(y) + t + 3),
    D = (A + 1)(A + 2t + 6).

## Main results

All are identities over an arbitrary commutative ring.

* `LGT.SU3Vertex.LoopChart.edgeNear_symmetric`: `q(x, y) = F(x, y) - V(x) + 2 V(y)`.
* `LGT.SU3Vertex.LoopChart.intercept_shift`: `F(x + i, y - i) = F(x, y) - D i`, where `i` is added
  to, or subtracted from, all three entries.
* `LGT.SU3Vertex.LoopChart.volume_shift`: `V(x + i) = V(x) + i (i (i + S(x)) + P(x))`.

So along a chain, where `x + y` is constant, `q` is the sum of an affine function and two cubics in
the index.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.FourTerm

variable {R : Type*} [CommRing R]

/-- The second elementary symmetric function `P(x) = x₀x₁ + x₁x₂ + x₂x₀`. -/
def second (x : Fin 3 → R) := x 0 * x 1 + x 1 * x 2 + x 2 * x 0

/-- The sum `A = S(x) + S(y) + t + 3`, constant along a chain. -/
def faceTotal (x y : Fin 3 → R) (t : R) := perimeter x + perimeter y + t + 3

/-- The polynomial `F(x, y) = (A + 1)(A (S(y) + t + 4) + P(x) - P(y) + t + 3)`. -/
def intercept (x y : Fin 3 → R) (t : R) :=
  let A := faceTotal x y t
  (A + 1) * (A * (perimeter y + t + 4) + second x - second y + t + 3)

/-- The number `D = (A + 1)(A + 2t + 6)` by which `F` decreases in one step of the chain. -/
def decrement (x y : Fin 3 → R) (t : R) :=
  let A := faceTotal x y t
  (A + 1) * (A + 2 * t + 6)

/-- `near r (x + 1) y = F(x, y) - V(x) + 2 V(y)` for the leg factors `r = factors x y (t + 2)`. -/
theorem symmetric_near (x y : Fin 3 → R) (t : R) :
    near (factors x y (t + 2)) (x + 1) y =
      intercept x y t - volume x + 2 * volume y := by
  simp [near, factors, intercept, faceTotal, perimeter, second, volume]
  ring

/-- **Symmetric form.** `q(x, y) = F(x, y) - V(x) + 2 V(y)`. -/
theorem edgeNear_symmetric (x y : Fin 3 → ℕ) (t : ℕ) :
    edgeNear x y t = intercept (counts x) (counts y) (t : R) -
      volume (counts x) + 2 * volume (counts y) := by
  simp only [edgeNear, rates, ite_true, symmetric_near]

/-- `D` is symmetric in `x` and `y`. -/
theorem decrement_symm (x y : Fin 3 → R) (t : R) :
    decrement y x t = decrement x y t := by
  simp only [decrement, faceTotal, add_comm (perimeter y) (perimeter x)]

/-- **Affine dependence.** `F(x + i, y - i) = F(x, y) - D i`. -/
theorem intercept_shift (x y : Fin 3 → R) (t i : R) :
    intercept (x + fun _ ↦ i) (y - fun _ ↦ i) t =
      intercept x y t - decrement x y t * i := by
  simp only [intercept, faceTotal, perimeter, second, Pi.add_apply, Pi.sub_apply, decrement]
  ring

/-- `V(x + i) = V(x) + i (i (i + S(x)) + P(x))`. -/
theorem volume_shift (x : Fin 3 → R) (i : R) :
    volume (x + fun _ ↦ i) = volume x + i * (i * (i + perimeter x) + second x) := by
  simp only [volume, perimeter, second, Pi.add_apply]
  ring

end LGT.SU3Vertex.LoopChart

end

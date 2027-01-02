/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RowPolynomials

/-!
# Seven integers that determine the equations of the zero eigenvector

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

On the chain with `n + 2` kets, the zero eigenvector of the seventh Casimir operator satisfies
`n + 1` equations with four terms each. The coefficients of row `i` are `Q.zeroRow n t i`; they are
products of `V(X) = X₀ X₁ X₂` and `edgeNear` at the triples `x + i`, `y + n - i`. By
`RowPolynomials.lean` they are polynomials in `i` with few coefficients.

## Main definitions

* `LGT.SU3Vertex.LoopChart.RowConstants`: seven integers, two for each of the cubics `V(x + i)` and
  `V(y + j)`, and three for the affine parts of the two values of `edgeNear`.
* `LGT.SU3Vertex.LoopChart.RowConstants.row`: the four coefficients of row `i` computed from them.
* `LGT.SU3Vertex.LoopChart.LoopChain.compile`: the seven integers of a chain.

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.compile_eq`: `(Q.compile n t).row i = Q.zeroRow n t i` for
`0 ≤ i ≤ n`. So after the seven integers are computed once, each row needs a fixed number of
integer operations.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.FourTerm

/-- The integers that determine the `n + 1` equations of a chain with `n + 2` kets. -/
structure RowConstants (n : ℕ) where
  /-- The cubic `V(x + i)`. -/
  x : VolumeCubic
  /-- The cubic `V(y + j)`. -/
  y : VolumeCubic
  /-- The value `F(x, y + n)` of `intercept`. -/
  forward : ℤ
  /-- The value `F(y + n, x)` of `intercept`. -/
  backward : ℤ
  /-- The value `D` of `decrement`, the slope of both affine functions. -/
  slope : ℤ
deriving Repr

/-- The four coefficients of row `i`, `(Y Y', Y p, X q, X X')`, with `X = V(x + i + 1)`,
`X' = V(x + i + 2)`, `Y = V(y + n - i + 1)`, `Y' = V(y + n - i + 2)`,
`p = backward + slope i - V(y + n - i) + 2 V(x + i)` and
`q = forward - slope i - V(x + i) + 2 V(y + n - i)`. The first is zero for `i = 0` and the last for
`i = n`. -/
def RowConstants.row {n : ℕ} (C : RowConstants n) (i : ℕ) : Row ℤ :=
  let j := n - i
  let u := C.x.eval i
  let v := C.y.eval j
  let U := C.x.eval (i + 1)
  let V := C.y.eval (j + 1)
  let h := C.slope * i
  let p := C.backward + h - v + 2 * u
  let q := C.forward - h - u + 2 * v
  ⟨if i = 0 then 0 else V * C.y.eval (j + 2), V * p, U * q,
    if i = n then 0 else U * C.x.eval (i + 2)⟩

namespace LoopChain

variable (Q : LoopChain) (n t : ℕ)

/-- The seven integers for the `n + 1` equations of a chain with `n + 2` kets and excess `t`. -/
def compile : RowConstants n :=
  let x : Fin 3 → ℤ := counts Q.x
  let y : Fin 3 → ℤ := counts (rise Q.y n)
  ⟨compileVolume Q.x, compileVolume Q.y, intercept x y t, intercept y x t, decrement x y t⟩

/-- **The equations from seven integers.** `(Q.compile n t).row i = Q.zeroRow n t i` for
`i ≤ n`. -/
theorem compile_eq {i : ℕ} (hi : i ≤ n) :
    (Q.compile n t).row i = Q.zeroRow n t i := by
  simp only [compile, RowConstants.row, zeroRow, innerSlot, outerSlot,
    affine_left _ _ _ hi, affine_right _ _ _ hi,
    eval_volume _ Q.hx, eval_volume _ Q.hy, rise_succ]

end LoopChain

end LGT.SU3Vertex.LoopChart

end

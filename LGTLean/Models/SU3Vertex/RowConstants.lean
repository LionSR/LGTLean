/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RowPolynomials

/-!
# The seven constants of the ground recurrence

With parameters compiled once, evaluating an arbitrary row
takes six evaluations of a monic cubic with zero constant
term, two affine updates sharing the same product, and four
final products.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.FourTerm

structure RowConstants (n : ℕ) where
  x : VolumeCubic
  y : VolumeCubic
  forward : ℤ
  backward : ℤ
  slope : ℤ
deriving Repr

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

/-- Constants for the n+1 rows of a chain of dimension n+2. -/
def compile : RowConstants n :=
  let x : Fin 3 → ℤ := counts Q.x
  let y : Fin 3 → ℤ := counts (rise Q.y n)
  ⟨compileVolume Q.x, compileVolume Q.y, intercept x y t, intercept y x t, decrement x y t⟩

theorem compile_eq {i : ℕ} (hi : i ≤ n) :
    (Q.compile n t).row i = Q.zeroRow n t i := by
  simp only [compile, RowConstants.row, zeroRow, innerSlot, outerSlot,
    affine_left _ _ _ hi, affine_right _ _ _ hi,
    eval_volume _ Q.hx, eval_volume _ Q.hy, rise_succ]

end LoopChain

end LGT.SU3Vertex.LoopChart

end

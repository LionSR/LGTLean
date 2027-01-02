/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailDisplacements

/-!
# A common bound for all columns to the right of a given one

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`.

Let `A = Q.mat false n t` and `B = Q.mat true n t` be the real five-diagonal matrices of `T_A T_A†`
and `T_B T_B†`, with denominators cleared, in chains of `n + 1` kets with the signs `(-1)^j`, which
have `t` unpaired determinants for `A` and `t + 1` for `B`. Their off-diagonal entries are
nonpositive. In the sector with `n + 2` kets the nonzero eigenvalues of the seventh Casimir operator
`(T_A T_B)† T_A T_B` are those of `A B`, divided by `Q.totalScale n t > 0`.

After sorting both triples and, if necessary, reversing the chain, `X = (i, i + a₁, i + a₁ + a₂)`
and `Y = (j, j + a₃, j + a₃ + a₄)`, `j = n - i`, with gaps `a_k ≥ 0` and `2 a₁ + a₂ ≤ 2 a₃ + a₄`.
Three linear images of the orthant `[0, ∞)⁴`, the chambers `both`, `last`, `first` (`Chamber`),
cover this cone of gaps. With `i - 1`, `j - 2` and `t` one gets seven free nonnegative variables
`z : Fin 7 → ℝ`.

The absolute sum of column `i + r` of the factor `s` is at most `massAt c s z r`, a polynomial in
`z` and `r`. The result is that, for all real `0 ≤ r ≤ n - i` and both factors, it is at most one
polynomial `F(z)` (`envelope c`) that does not depend on `r` and `s`.

By `TailDisplacements.lean` it is enough that the coefficients of six polynomials in eight
variables are nonnegative, one for each chamber and factor. This is checked by the Lean kernel
(`Net/PolynomialCertificate`).

## Main results

* `LGT.SU3Vertex.LoopChart.Shooting.tail_bound` — the bound.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

-- Check chambers sequentially to limit memory used by expanded coefficients.
set_option Elab.async false
set_option maxRecDepth 4000

private theorem both (s : Bool) : tail.input (residual .both s) = true := by
  cases s <;> decide +kernel

private theorem last (s : Bool) : tail.input (residual .last s) = true := by
  cases s <;> decide +kernel

private theorem first (s : Bool) : tail.input (residual .first s) = true := by
  cases s <;> decide +kernel

/-- For every chamber `c`, factor `s`, `z ≥ 0` and real `0 ≤ r ≤ z 5 + 2`, the column bound
`massAt c s z r` at distance `r` to the right of column `i = z 4 + 1` is at most the value of
`envelope c` at `z`. The value `r = z 5 + 2` is the last column. -/
theorem tail_bound (c : Chamber) (s : Bool) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ z 5 + 2) :
    massAt c s z r ≤ (envelope c).value z := by
  refine bound_of_input c s hz ?_ hr hr'
  cases c
  · exact both s
  · exact last s
  · exact first s

end LGT.SU3Vertex.LoopChart.Shooting

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingChambers

/-!
# The weights in the combination of the bounds at a first zero

On a chain of `n + 1` columns, described by gap parameters `z_0, …, z_3`, distances `z_4 = i - 1`,
`z_5 = n - i - 2` and the number `z_6 = t` of determinant creators, four numbers are compared at a
column `i`: two lower bounds `L`, `U` for the square `r` of a coupling constant at which a solution
of the eigenvalue equation has its first zero, an upper bound `W` for `r` on the whole chain, and a
bound `F` for the column sums from column `i` on. For nonnegative weights `a, b, c, d` with
`a > 0`, the polynomial inequality

    W (a + b) + 5 F² (c + d) ≤ L (a + c) + U (b + d)

together with `L < r`, `U ≤ r` and `r ≤ W` implies `5 F² < r`. This file fixes the weights. With
`S` the sum of the residual quanta of the two triples (`skew`),

    a = 10n + t,    b = 0,    c = S,  d = 0    if the zero occurs for the species `A`,
    a = 22n + 32t,  b = 30t,  c = S,  d = S    if it occurs for the species `B`.

The species is the orientation of the chain whose determinant creators are in excess; in the code it
is the Boolean `s`, with `s = true` for `B`.

They were found by a search; only the inequality, which is checked in the kernel, matters.

## Main definitions

* `weightA`, `weightB`, `weightD` (in `LGT.SU3Vertex.LoopChart.Shooting`): the weights `a`, `b`,
  `d`. The argument `f : ℕ → R` embeds the numerical constants, so that they can be used for real
  numbers and for polynomial expressions.
* `LGT.SU3Vertex.LoopChart.Shooting.spanSize`: the length `n = z_4 + z_5 + 3`.

The signs of the weights are in `LGT.SU3Vertex.LoopChart.Shooting.weights_pos`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

section Weights

variable {R : Type*} [Add R] [Mul R] (f : ℕ → R) (s : Bool) (N t S : R)

/-- The weight `a`: `22 N + 32 t` for the species `B` and `10 N + t` for `A`. -/
def weightA := if s then f 22 * N + f 32 * t else f 10 * N + t
/-- The weight `b`: `30 t` for the species `B` and `0` for `A`. -/
def weightB := if s then f 30 * t else f 0
/-- The weight `d`: `S` for the species `B` and `0` for `A`. -/
def weightD := if s then S else f 0

end Weights

/-- The length `n = z_4 + z_5 + 3` of the chain, where the column has the distances `z_4 + 1` and
`z_5 + 2` from the two ends. -/
def spanSize {R : Type*} [Add R] [OfNat R 2] [One R] (z : Fin 7 → R) :=
  z 4 + z 5 + 2 + 1

/-- The inclusion of `ℕ` in `ℝ`, as a function. -/
def natReal (a : ℕ) : ℝ := a

/-- For `N > 0` and `t, S ≥ 0` the weight `a` is positive, and `b`, `S` and `d` are nonnegative. -/
theorem weights_pos (s : Bool) {N t S : ℝ} (hn : 0 < N) (ht : 0 ≤ t) (hs : 0 ≤ S) :
    0 < weightA natReal s N t ∧ 0 ≤ weightB natReal s t ∧
    0 ≤ S ∧ 0 ≤ weightD natReal s S := by
  cases s <;> dsimp only [weightA, weightB, weightD, natReal, Bool.false_eq_true,
    ite_true, ite_false] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

end LGT.SU3Vertex.LoopChart.Shooting

end

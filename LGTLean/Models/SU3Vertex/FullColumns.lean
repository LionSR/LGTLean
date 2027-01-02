/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailEnvelope

/-!
# A bound for the column sums on the whole chain

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of
a trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive
kets, taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators
cleared. The chain has triples `X, Y` of link quanta for the two orientations of a closed circuit,
and the determinant creator of `A` occurs `t` times.

Let `m_s(X, Y, t)` be the sum of the absolute values of a column of `M_s` (`colMass`). For the
triples `X = (i, i + A, i + A + B)` and `Y = (j, j + C, j + C + D)` this is `wholeMass c s z i j`.
The gaps `A, B, C, D ≥ 0` are linear functions of parameters `z_0, …, z_3 ≥ 0`, in one of the three
cases `c : Chamber` into which the condition `2A + B ≤ 2C + D` is divided, and `z_6 = t`.

## Main result

`LGT.SU3Vertex.LoopChart.Shooting.whole_column`: for all real `z ≥ 0` and `i, j ≥ 0`,

    wholeMass c s z i j ≤ wholeValue c s z (i + j).

On a chain `i + j = n` is constant, so the right-hand side bounds all columns at once. In the cases
`both` and `last` it is the value of `m_s` at the end `i = 0`; in the case `first` it is a
combination of values at both ends, see `fullEnvelope`.

The inequalities are certified by coefficients. An `Expr k` is a polynomial expression with integer
coefficients in `k` variables. The Boolean test `Grid.input` evaluates its positive and its negative
part at one large integer point, so that all coefficients can be read off as digits, and returns
`true` only if every coefficient is nonnegative. The kernel evaluates it through `decide +kernel`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

/-- The difference of the two sides of `whole_column`, with `i` and `j` in the places `4` and
`5`. -/
private def majorant (c : Chamber) (s : Bool) : Expr 7 :=
  whole c s (.var 4 + .var 5) - wholeMass c s Expr.var (.var 4) (.var 5)

/-- The difference `majorant` has no negative coefficients. -/
private theorem check (c : Chamber) (s : Bool) :
    short.input (majorant c s) = true := by
  cases c <;> cases s <;> decide +kernel

/-- **Column bound for the whole chain.** For real `z, i, j ≥ 0` the column sum `m_s` at the
triples with the gaps of `z` and the distances `i`, `j` to the two ends is at most
`wholeValue c s z (i + j)`. -/
theorem whole_column (c : Chamber) (s : Bool) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i)
    {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    wholeMass c s z i j ≤ wholeValue c s z (i + j) := by
  let y : Fin 7 → ℝ := ![z 0, z 1, z 2, z 3, i, j, z 6]
  have hy (k) : 0 ≤ y k := by
    fin_cases k <;> simp only [y] <;> first | exact hi | exact hj | exact hz _
  have hh := Grid.nonneg short_good (check c s) y hy
  have he : (majorant c s).value y = wholeValue c s z (i + j) - wholeMass c s z i j := by
    change (whole c s _).value y - _ = _
    rw [whole_value]
    apply congrArg₂ (· - ·)
    · rfl
    · cases c <;> cases s <;> rfl
  rwa [he, sub_nonneg] at hh

end LGT.SU3Vertex.LoopChart.Shooting

end

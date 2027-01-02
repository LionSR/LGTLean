/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailEnvelope

/-!
# A bound for all columns to the right of a given one, as a single polynomial inequality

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

Let `G_s(i, j)` be the polynomial that bounds the absolute sum of a column of the factor `s` with
link numbers `X`, `Y` as above (`wholeMass`). The columns to the right of column `i` are those
with `(i + r, j - r)`, `0 ≤ r ≤ j = n - i`. The aim is a bound `G_s(i + r, j - r) ≤ F(i, j)` by
one polynomial `F` (`tailEnvelope`) for both factors `s` and all real `r` in this interval.

Writing `m = j - r ≥ 0` the difference

  `F(i, m + r) - G_s(i + r, m)`   (`residual c s`)

is a polynomial in the eight nonnegative variables consisting of the four gap parameters, `i`,
`m`, `t` and `r`. This file shows that the bound follows if its coefficients are nonnegative. The
coefficients are checked in `TailChecks.lean`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.Shooting.residual` — the difference as a formal expression in eight
  variables.

## Main results

* `LGT.SU3Vertex.LoopChart.Shooting.bound_of_input` — the coefficient check implies the bound.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

private def anchor {R : Type*} [Add R] (u : Fin 8 → R) : Fin 7 → R :=
  ![u 0, u 1, u 2, u 3, u 4, u 5 + u 7, u 6]

/-- The polynomial `F(i, m + r) - G_s(i + r, m)` in eight variables: the four gap parameters, `i`,
`m`, `t`, `r`, in this order. Here `F` is the common bound `tailEnvelope c` and `G_s` the column
bound `wholeMass c s`. -/
def residual (c : Chamber) (s : Bool) : Expr 8 :=
  (tailEnvelope c).bind (anchor Expr.var) -
    wholeMass c s (anchor Expr.var) (.var 4 + .var 7) (.var 5)

/-- The value of the formal expression `residual c s` at real numbers. -/
theorem evaluate (c : Chamber) (s : Bool) (u : Fin 8 → ℝ) :
    (residual c s).value u =
      (tailEnvelope c).value (anchor u) - wholeMass c s (anchor u) (u 4 + u 7) (u 5) := by
  change ((tailEnvelope c).bind _).value u - _ = _
  rw [Expr.value_bind]
  apply congrArg₂ (· - ·)
  · apply congrArg ((tailEnvelope c).value)
    funext i
    fin_cases i <;> rfl
  · cases c <;> cases s <;> rfl

private theorem transport (c : Chamber) (s : Bool) (z : Fin 7 → ℝ) (r : ℝ) :
    massAt c s z r = wholeMass c s (tailInputs z (z 4 + 1) (z 5 + 2))
      (z 4 + 1 + r) (z 5 + 2 - r) := by
  unfold wholeMass massAt
  congr 1
  · funext i
    cases c <;> fin_cases i <;> simp [wholeLeft, left, tailInputs, gapA, gapB] <;> ring
  · funext i
    cases c <;> fin_cases i <;> simp [wholeRight, right, tailInputs, gapC, gapD] <;> ring

private theorem upper (E : Expr 7) (z : Fin 7 → ℝ) :
    (E.bind (tailInputs Expr.var (.var 4 + 1) (.var 5 + 2))).value z =
      E.value (tailInputs z (z 4 + 1) (z 5 + 2)) := by
  rw [Expr.value_bind]
  apply congrArg (E.value)
  funext i
  fin_cases i <;> rfl

/-- If the coefficients of `residual c s` pass the check of nonnegativity, then
`massAt c s z r ≤ F` for all `z ≥ 0` and real `0 ≤ r ≤ z 5 + 2`, where `massAt c s z r` bounds the
column sum at distance `r` to the right and `F` is the value of `envelope c` at `z`. -/
theorem bound_of_input (c : Chamber) (s : Bool) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i)
    (check : tail.input (residual c s) = true)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ z 5 + 2) :
    massAt c s z r ≤ (envelope c).value z := by
  let u : Fin 8 → ℝ := ![z 0, z 1, z 2, z 3, z 4 + 1, z 5 + 2 - r, z 6, r]
  have hu (i) : 0 ≤ u i := by
    fin_cases i
    · exact hz 0
    · exact hz 1
    · exact hz 2
    · exact hz 3
    · exact add_nonneg (hz 4) zero_le_one
    · exact sub_nonneg.mpr hr'
    · exact hz 6
    · exact hr
  have he : anchor u = tailInputs z (z 4 + 1) (z 5 + 2) := by
    simp [anchor, u, tailInputs]
  have hm := Grid.nonneg tail_good check u hu
  rw [evaluate, he, sub_nonneg] at hm
  rw [transport, envelope, upper]
  exact hm

end LGT.SU3Vertex.LoopChart.Shooting

end

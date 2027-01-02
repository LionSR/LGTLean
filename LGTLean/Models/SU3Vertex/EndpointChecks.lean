/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailEnvelope
import LGTLean.Models.SU3Vertex.ContactCoefficients

/-!
# The first two columns bound the eigenvalues of the product of the two factors

Let `Q : LoopChain` and the number `t` of unpaired determinants describe a sector of a trivalent
`SU(3)` vertex with `n + 2` naive kets. The nonzero eigenvalues of the seventh Casimir operator
`C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) on it are those of `A B`, divided by
`Q.totalScale n t > 0`. Here `A = Q.mat false n t` and `B = Q.mat true n t` are real five-diagonal
matrices of order `n + 1` with nonpositive off-diagonal entries.

In column `j` let `X = Q.x + j` and `Y = Q.y + n - j` be the triples of link powers
(`Q.leftCounts n j`, `Q.rightCounts n j`), and `v_j = X₀ X₁ X₂` (`Q.volumeAt n j`). Above the
diagonal `A_{j-1,j} = -v_j p_j` and `A_{j-2,j} = -v_j v_{j-1}` with
`p_j = Q.rateAt false n t j > 0`, and `B` has the same form with `q_j = Q.rateAt true n t j`. Let
`T = Q.stepScale n t`. Every eigenvalue `σ² > 0` of `A B`, `σ > 0`, satisfies `σ ≤ T²`.

After sorting both triples and, if necessary, reversing the chain, `X = (i, i + a₁, i + a₁ + a₂)`
and `Y = (j, j + a₃, j + a₃ + a₄)`, `j = n - i`, with gaps `a_k ≥ 0` and `2 a₁ + a₂ ≤ 2 a₃ + a₄`.
Three linear images of the orthant `[0, ∞)⁴`, the chambers `both`, `last`, `first` (`Chamber`),
cover this cone of gaps. With `i - 1`, `j - 2` and `t` one gets seven free nonnegative variables
`z : Fin 7 → ℝ`.

For the whole chain the same gaps are used with the chain length `n = z 4 + 2 ≥ 2`.
`wholeValue c s z n` is a polynomial that bounds the absolute column sums of the factor `s` in all
columns. The result is

  `W_A W_B ≤ p_2 q_1 A_{00}`

for the two bounds `W_A, W_B`, in every chamber and for all nonnegative values of the variables.
Every eigenvalue `σ²` of `A B` is at most `W_A W_B`, so `σ² ≤ p_2 q_1 A_{00}`. This excludes a
first zero of the second component at site `1` when its initial value is small
(`LoopShooting.lean`).

The inequalities are proved by comparing the coefficients of polynomials. The Lean kernel carries
this out on natural numbers in which the coefficients are packed as digits
(`Net/PolynomialCertificate`).

Here the degree is twelve.

## Main results

* `LGT.SU3Vertex.LoopChart.Shooting.endpoint_bound` — the inequality.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

/-- No displacement variable is needed at the endpoint. This smaller
grid has only 426,049 positions. -/
private def initial : Plan 6 where
  small := ⟨![1466, 1334, 1309, 249, 243, 47], 1466, 6, 37⟩
  large := ⟨![35504, 33160, 28891, 2405, 917, 250], 35504, 12, 63⟩
  period := 10788
  levels := 5

private theorem initial_good : initial.good = true := by decide +kernel

private def params : Fin 7 → Expr 6 :=
  ![.var 0, .var 1, .var 2, .var 3, .var 4, .var 4, .var 5]

private def capacity (c : Chamber) : Circuit 6 :=
  let x := wholeLeft c params (.lit 0)
  let y := wholeRight c params (.var 4 + 2)
  let t := Expr.var 5
  Circuit.of (front false x y t * opposite false x y t) * Circuit.of (siteValue false x y t)

private def term (c : Chamber) (s : Bool) :=
  (fullEnvelope c s).bind (fullInputs params (.var 4 + 2))

private def normProduct (c : Chamber) : Circuit 6 :=
  Circuit.of (term c false) * Circuit.of (term c true)

set_option Elab.async false
set_option maxRecDepth 4000

private theorem product_ready (c : Chamber) : (normProduct c).ready initial = true := by
  cases c <;> decide +kernel

private theorem capacity_ready (c : Chamber) : (capacity c).ready initial = true := by
  cases c <;> decide +kernel

private theorem both : (normProduct .both).check initial (capacity .both) = true :=
  by decide +kernel

private theorem last : (normProduct .last).check initial (capacity .last) = true :=
  by decide +kernel

private theorem first : (normProduct .first).check initial (capacity .first) = true :=
  by decide +kernel

/-- For every chamber `c` and nonnegative `z`, with the chain length `n = z 4 + 2` and the link
numbers `x`, `y` of column `0`, the product of the two bounds `wholeValue c s z n` for the
absolute column sums is at most `p_2 q_1 A_{00}`, where `p_2 = front false x y t`,
`q_1 = opposite false x y t`, `A_{00} = siteValue false x y t` and `t = z 6`. -/
theorem endpoint_bound (c : Chamber) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i) :
    let x := wholeLeft c z 0
    let y := wholeRight c z (z 4 + 2)
    wholeValue c false z (z 4 + 2) * wholeValue c true z (z 4 + 2) ≤
      front false x y (z 6) * opposite false x y (z 6) * siteValue false x y (z 6) := by
  let y : Fin 6 → ℝ := ![z 0, z 1, z 2, z 3, z 4, z 6]
  have hy (i) : 0 ≤ y i := by fin_cases i <;> simp only [y] <;> exact hz _
  have ht : (normProduct c).check initial (capacity c) = true := by
    cases c
    · exact both
    · exact last
    · exact first
  have h := Circuit.le initial_good (product_ready c) (capacity_ready c) ht y hy
  have hv (s : Bool) : wholeValue c s z (z 4 + 2) = (term c s).value y := by
    rw [wholeValue, term, Expr.value_bind]
    apply congrArg ((fullEnvelope c s).value)
    funext i
    fin_cases i <;> rfl
  dsimp only
  rw [hv, hv]
  cases c <;> exact h

end LGT.SU3Vertex.LoopChart.Shooting

end

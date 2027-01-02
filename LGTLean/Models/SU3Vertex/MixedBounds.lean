/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.KetLoops
import LGTLean.Models.SU3Vertex.LoopFactors
import LGTLean.Net.PolynomialCertificate.Packed

/-!
# A polynomial inequality for two consecutive steps

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of a
trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive kets,
taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators cleared. The
chain has triples `X, Y` of link quanta for the two orientations of a closed circuit, and the
determinant creator of `A` occurs `t` times for `M_A` and `t + 1` times for `M_B`.

The off-diagonal entry of `M_s` for one step is `-V(X) p_s(X, Y)`, `V(X) = X₀ X₁ X₂`, and the
diagonal entry is `d_s(X, Y)`. Here `p_A`, `d_A` are `activeNear`, `activeCenter` at the excess
`t + 1`, and `p_B`, `d_B` are `passiveNear`, `passiveCenter`, with the three leg factors `factors`.
They are polynomials in `X, Y ∈ ℝ³` and `t`. Write `s'` for the species other than `s`.

## Main result

`LGT.SU3Vertex.LoopChart.margin_pos`: for all real `X, Y ≥ 0`, `t ≥ 0`, both values of `s`, and
`(P, R) = (X, Y + 2)` or `(Y + 2, X)`,

    2 p_s(X + 1, Y + 1) p_{s'}(X + 2, Y) > 7 d_s(P, R).

Multiplied by `V(X + 1) V(X + 2)`, it compares the path of two single steps with the direct step of
length two (`mixed_entries`).

The inequalities are certified by coefficients. An `Expr k` is a polynomial expression with integer
coefficients in `k` variables. The Boolean tests `Expr.check` and `Grid.input` evaluate its positive
and its negative part at one large integer point, so that all coefficients can be read off as
digits, and return `true` only if every coefficient is nonnegative (for `Grid.input`, if the weights
of the grid separate the monomials, which `Grid.good` tests). The kernel evaluates them through
`decide +kernel`. Applied to `f - 1` such a test gives `f > 0` at all nonnegative arguments. The
polynomial `margin` has degree six in seven variables.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- `2 p_s(x + 1, y + 1) p_{s'}(x + 2, y) - 7 d_s(x, y + 2)`, where `s'` is the species other than
`s`. For `rev = true` the arguments of the last term are interchanged. -/
def margin {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (s rev : Bool) (x y : Fin 3 → R) (t : R) :=
  let r := factors x (y + 1 + 1) (t + 1)
  let g := factors x (y + 1 + 1) (t + 2)
  let p := if rev then y + 1 + 1 else x
  let q := if rev then x else y + 1 + 1
  if s then
    2 * (passiveNear g (x + 1) (y + 1) * activeNear r (x + 1 + 1) y (t + 1)) -
      (2 + 2 + 2 + 1 : R) * passiveCenter g p q
  else
    2 * (activeNear r (x + 1) (y + 1) (t + 1) * passiveNear g (x + 1 + 1) y) -
      (2 + 2 + 2 + 1 : R) * activeCenter r p q (t + 1)

/-- The polynomial `margin` as an expression in the variables `x₀, x₁, x₂, y₀, y₁, y₂, t`. -/
def marginExpr (s rev : Bool) : Expr 7 :=
  margin s rev ![Expr.var 0, Expr.var 1, Expr.var 2] ![Expr.var 3, Expr.var 4, Expr.var 5]
    (Expr.var 6)

/-- All coefficients of `margin - 1` are nonnegative, for the four choices of `s` and `rev`. -/
theorem margin_check (s rev : Bool) :
    ((marginExpr s rev).minus (.lit 1)).check 28 = true := by
  cases s <;> cases rev <;> decide +kernel

/-- **Two-step inequality.** `7 d_s(x, y + 2) < 2 p_s(x + 1, y + 1) p_{s'}(x + 2, y)` for all real
`x, y, t ≥ 0`, and the same with the arguments of `d_s` interchanged (`rev = true`). -/
theorem margin_pos (s rev : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < margin s rev x y t := by
  let v : Fin 7 → ℝ := ![x 0, x 1, x 2, y 0, y 1, y 2, t]
  have hv (i : Fin 7) : 0 ≤ v i := by
    fin_cases i
    · exact hx 0
    · exact hx 1
    · exact hx 2
    · exact hy 0
    · exact hy 1
    · exact hy 2
    · exact ht
  have he : (marginExpr s rev).value v = margin s rev x y t := by
    cases s <;> cases rev <;> rfl
  rw [← he]
  exact Expr.pos _ (margin_check s rev) v hv

end LGT.SU3Vertex.LoopChart

end

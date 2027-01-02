/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.MixedBounds
import LGTLean.Models.SU3Vertex.CasimirFactors

/-!
# Polynomial inequalities across three consecutive steps

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of a
trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive kets,
taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators cleared. The
chain has triples `X, Y` of link quanta for the two orientations of a closed circuit, and the
determinant creator of `A` occurs `t` times for `M_A` and `t + 1` times for `M_B`.

The off-diagonal entry of `M_s` for one step is `-V(X) p_s(X, Y)`, `V(X) = X₀ X₁ X₂`, and the
diagonal entry is `d_s(X, Y)`. This file defines `p_s = edgeValue s` and `d_s = siteValue s` as
polynomials in `X, Y, t` over an arbitrary ring. At natural numbers they equal the entries
`adjacent` and `center` (`edgeValue_counts`, `siteValue_counts`).

## Main result

`LGT.SU3Vertex.LoopChart.packedMargin_pos`: for all real `X, Y, t ≥ 0`,

    2 p_s(X + 1, Y + 2) p_s(X + 3, Y) > 7 d_s(X, Y + 3),
    3 p_s(X + 2, Y + 1) > 2 p_s(X + 1, Y + 2),

and the first also holds with `d_s(Y + 3, X)` on the right.

The inequalities are certified by coefficients. An `Expr k` is a polynomial expression with integer
coefficients in `k` variables. The Boolean tests `Expr.check` and `Grid.input` evaluate its positive
and its negative part at one large integer point, so that all coefficients can be read off as
digits, and return `true` only if every coefficient is nonnegative (for `Grid.input`, if the weights
of the grid separate the monomials, which `Grid.good` tests). The kernel evaluates them through
`decide +kernel`. Applied to `f - 1` such a test gives `f > 0` at all nonnegative arguments.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

section Raw

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s rev : Bool) (x y : Fin 3 → R) (t : R)

/-- The polynomial `p_s(x, y)` at excess `t`: minus the entry of `M_s` in the neighbouring row,
divided by `x₀ x₁ x₂`. -/
def edgeValue :=
  if s then passiveNear (factors x y (t + 2)) x y
  else activeNear (factors x y (t + 1)) x y (t + 1)

/-- The polynomial `d_s(x, y)` at excess `t`: the diagonal entry of `M_s`. -/
def siteValue :=
  if s then passiveCenter (factors x y (t + 2)) x y
  else activeCenter (factors x y (t + 1)) x y (t + 1)

/-- `2 p_s(x + 1, y + 2) p_s(x + 3, y) - 7 d_s(x, y + 3)`. For `rev = true` the arguments of `d_s`
are interchanged. -/
def longMargin :=
  2 * (edgeValue s (x + 1) (y + 1 + 1) t * edgeValue s (x + 1 + 1 + 1) y t) -
    (2 + 2 + 2 + 1 : R) * siteValue s (if rev then y + 1 + 1 + 1 else x)
      (if rev then x else y + 1 + 1 + 1) t

/-- `3 p_s(x + 2, y + 1) - 2 p_s(x + 1, y + 2)`: in one step `p_s` decreases by less than one
third. -/
def slopeMargin :=
  (2 + 1 : R) * edgeValue s (x + 1 + 1) (y + 1) t -
    2 * edgeValue s (x + 1) (y + 1 + 1) t

end Raw

/-- The polynomial `longMargin` (`long = true`) or `slopeMargin` (`long = false`) as an expression
in the variables `x₀, x₁, x₂, y₀, y₁, y₂, t`. -/
def packedMargin (s rev long : Bool) : Expr 7 :=
  let x := ![Expr.var 0, Expr.var 1, Expr.var 2]
  let y := ![Expr.var 3, Expr.var 4, Expr.var 5]
  if long then longMargin s rev x y (Expr.var 6)
  else slopeMargin s x y (Expr.var 6)

/-- All coefficients of `longMargin - 1` and of `slopeMargin - 1` are nonnegative. -/
theorem packedMargin_check (s rev long : Bool) :
    ((packedMargin s rev long).minus (.lit 1)).check 28 = true := by
  cases long <;> cases s <;> cases rev <;> decide +kernel

/-- **Three-step inequalities.** `longMargin` and `slopeMargin` are strictly positive at all real
`x, y, t ≥ 0`. -/
theorem packedMargin_pos (s rev long : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 < if long then longMargin s rev x y t else slopeMargin s x y t := by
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
  have he : (packedMargin s rev long).value v =
      if long then longMargin s rev x y t else slopeMargin s x y t := by
    cases long <;> cases s <;> cases rev <;> rfl
  rw [← he]
  exact Expr.pos _ (packedMargin_check s rev long) v hv

/-- At natural numbers `p_s` is the off-diagonal coefficient `adjacent s` of the matrix of
`T_s T_s†`. -/
theorem edgeValue_counts (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    edgeValue s (counts x) (counts y) (t : ℝ) = adjacent s x y t := by
  cases s <;> simp [edgeValue, adjacent, rates]

/-- At natural numbers `d_s` is the diagonal entry `center s` of the matrix of `T_s T_s†`. -/
theorem siteValue_counts (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    siteValue s (counts x) (counts y) (t : ℝ) = center s x y t := by
  cases s <;> simp [siteValue, center, rates]

end LGT.SU3Vertex.LoopChart

end

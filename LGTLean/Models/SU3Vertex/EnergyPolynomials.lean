/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# A polynomial inequality at one edge of the chain

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of
a trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive
kets, taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators
cleared. The chain has triples `X, Y` of link quanta for the two orientations of a closed circuit,
and the determinant creator of `A` occurs `t` times.

The diagonal entry of `M_s` is `d_s(X, Y) = siteValue s X Y t`, and the entry for one step is
`-V(X) p_s(X, Y)`, with `V(X) = X₀ X₁ X₂` and `p_s(X, Y) = edgeValue s X Y t`. Let
`H(X, Y) = ∏_i (t + 3 + Σ_{k ≠ i} (X_k + Y_k))` (`unitScale`).

## Main result

`LGT.SU3Vertex.LoopChart.edge_energy`: let `x, y, t ≥ 0` be real, `h = H(x + 1, y)/2`, and let `d`
be one of the diagonal entries `d_s(x, y + 1)`, `d_s(x + 1, y)` at the two ends of the edge between
the columns with triples `(x, y + 1)` and `(x + 1, y)`. Then

    h² + |d - h²| + (L + R)/4 < h p_s(x + 1, y),
    L = V(y + 2) p_s(y + 2, x),   R = V(y + 1) p_s(y + 1, x + 2).

Here `L` and `R` bound the other entries in the same row and column after a diagonal change of
basis. The inequality implies that the quadratic form of a shifted matrix is negative
(`WeightedEnergy.lean`). Without the absolute value it is a pair of polynomial inequalities.

The inequalities are certified by coefficients. An `Expr k` is a polynomial expression with integer
coefficients in `k` variables. The Boolean test `Expr.check` evaluates its positive and its negative
part at one large integer point, so that all coefficients can be read off as digits, and returns
`true` only if every coefficient is nonnegative. The kernel evaluates it through `decide +kernel`.
Applied to `f - 1` such a test gives `f > 0` at all nonnegative arguments.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

section Raw

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

/-- `L = V(y + 2) p_s(y + 2, x)`, the magnitude of the entry of `M_s` one row below the diagonal at
the triples `(x, y + 2)`. -/
def leftCost := volume (y + 1 + 1) * edgeValue s (y + 1 + 1) x t

/-- `R = V(y + 1) p_s(y + 1, x + 2)`, the magnitude of the entry of `M_s` one row below the
diagonal at the triples `(x + 2, y + 1)`. -/
def rightCost := volume (y + 1) * edgeValue s (y + 1) (x + 1 + 1) t

/-- With `H = H(x + 1, y)`, `p = p_s(x + 1, y)`, and `d = d_s(x, y + 1)` (`before = true`) or
`d = d_s(x + 1, y)` (`before = false`): the polynomial `2Hp + 4d - 2H² - (L + R)` for `plus = true`
and `2Hp - 4d - (L + R)` for `plus = false`. -/
def residual (before plus : Bool) :=
  let h := unitScale (x + 1) y t
  let p := edgeValue s (x + 1) y t
  let d := if before then siteValue s x (y + 1) t else siteValue s (x + 1) y t
  (if plus then 2 * h * p + (2 + 2 : R) * d - 2 * h * h
    else 2 * h * p - (2 + 2 : R) * d) - (leftCost s x y t + rightCost s x y t)

end Raw

/-- All coefficients of `residual - 1` are nonnegative in the eight cases. -/
theorem residual_check (s before plus : Bool) :
    ((residual s inputX inputY inputT before plus).minus (.lit 1)).check 28 = true := by
  cases s <;> cases before <;> cases plus <;> decide +kernel

/-- The polynomials `residual` are strictly positive for `x, y, t ≥ 0`. -/
theorem residual_pos (s before plus : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < residual s x y t before plus := by
  have he : (residual s inputX inputY inputT before plus).value (inputs x y t) =
      residual s x y t before plus := by
    cases s <;> cases before <;> cases plus <;> rfl
  rw [← he]
  exact Expr.pos _ (residual_check s before plus) _ (inputs_nonneg hx hy ht)

/-- The two cases of the absolute value, for real numbers. -/
private theorem abs_estimate {d h p c : ℝ}
    (ha : 0 < 2 * h * p + (2 + 2) * d - 2 * h * h - c)
    (hb : 0 < 2 * h * p - (2 + 2) * d - c) :
    (h / 2) ^ 2 + |d - (h / 2) ^ 2| + c / 4 < h / 2 * p := by
  rcases le_total (d - (h / 2) ^ 2) 0 with hl | hl
  · rw [abs_of_nonpos hl]
    linarith only [ha]
  · rw [abs_of_nonneg hl]
    linarith only [hb]

/-- **Inequality at an edge.** For real `x, y, t ≥ 0`, `h = H(x + 1, y)/2` and
`d ∈ {d_s(x, y + 1), d_s(x + 1, y)}`: `h² + |d - h²| + (L + R)/4 < h p_s(x + 1, y)`, where
`L = leftCost` and `R = rightCost`. -/
theorem edge_energy (s before : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    let c := leftCost s x y t + rightCost s x y t
    let h := unitScale (x + 1) y t / 2
    let d := if before then siteValue s x (y + 1) t else siteValue s (x + 1) y t
    h ^ 2 + |d - h ^ 2| + c / 4 < h * edgeValue s (x + 1) y t :=
  abs_estimate (residual_pos s before true hx hy ht) (residual_pos s before false hx hy ht)

end LGT.SU3Vertex.LoopChart

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# Monotonicity and a lower bound for the off-diagonal polynomial

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of
a trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive
kets, taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators
cleared. The chain has triples `X, Y` of link quanta for the two orientations of a closed circuit,
and the determinant creator of `A` occurs `t` times.

The off-diagonal entry of `M_s` for one step is `-V(X) p_s(X, Y)`, with `V(X) = X₀ X₁ X₂` and the
polynomial `p_s(X, Y) = edgeValue s X Y t` of degree three. Let
`H = ∏_i (t + 3 + Σ_{k ≠ i} (X_k + Y_k))` (`unitScale X Y t`).

## Main results

For real `X, Y, t ≥ 0`:

* `LGT.SU3Vertex.LoopChart.edge_left`: `p_s(X, Y) < p_s(X + 1, Y)`.
* `LGT.SU3Vertex.LoopChart.edge_right`: `p_s(X, Y) < p_s(X, Y + 1)`.
* `LGT.SU3Vertex.LoopChart.edge_scale`: `H/2 < p_s(X, Y)`.

Here `X + 1` means that one is added to all three entries. The inequalities are certified by
coefficients. An `Expr k` is a polynomial expression with integer coefficients in `k` variables. The
Boolean test `Expr.check` evaluates its positive and its negative part at one large integer point,
so that all coefficients can be read off as digits, and returns `true` only if every coefficient is
nonnegative. The kernel evaluates it through `decide +kernel`. Applied to `f - 1` such a test gives
`f > 0` at all nonnegative arguments.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- For `shift = true` the difference `p_s(x, y + 1) - p_s(x, y)` (`right = true`) or
`p_s(x + 1, y) - p_s(x, y)` (`right = false`). For `shift = false` the difference
`2 p_s(x, y) - H(x, y)`. -/
def growth {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
    (s shift right : Bool) (x y : Fin 3 → R) (t : R) :=
  if shift then
    (if right then edgeValue s x (y + 1) t else edgeValue s (x + 1) y t) -
      edgeValue s x y t
  else 2 * edgeValue s x y t - unitScale x y t

/-- All coefficients of `growth - 1` are nonnegative in each case. -/
theorem growth_check (s shift right : Bool) :
    ((growth s shift right inputX inputY inputT).minus (.lit 1)).check 20 = true := by
  cases s <;> cases shift <;> cases right <;> decide +kernel

variable (s : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

/-- The differences `growth` are strictly positive for `x, y, t ≥ 0`. -/
theorem growth_pos (shift right : Bool) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 < growth s shift right x y t := by
  have he : (growth s shift right inputX inputY inputT).value (inputs x y t) =
      growth s shift right x y t := by
    cases s <;> cases shift <;> cases right <;> rfl
  rw [← he]
  exact Expr.pos _ (growth_check s shift right) _ (inputs_nonneg hx hy ht)

/-- `p_s(x, y) < p_s(x + 1, y)` for real `x, y, t ≥ 0`. -/
theorem edge_left (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    edgeValue s x y t < edgeValue s (x + 1) y t :=
  sub_pos.mp (growth_pos s true false hx hy ht)

/-- `p_s(x, y) < p_s(x, y + 1)` for real `x, y, t ≥ 0`. -/
theorem edge_right (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    edgeValue s x y t < edgeValue s x (y + 1) t :=
  sub_pos.mp (growth_pos s true true hx hy ht)

/-- `H(x, y)/2 < p_s(x, y)` for real `x, y, t ≥ 0`. -/
theorem edge_scale (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    unitScale x y t / 2 < edgeValue s x y t :=
  (div_lt_iff₀' (by norm_num)).mpr (sub_pos.mp (growth_pos s false false hx hy ht))

end LGT.SU3Vertex.LoopChart

end

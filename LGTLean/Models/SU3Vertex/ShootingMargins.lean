/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingGrid
import LGTLean.Models.SU3Vertex.ScaleEstimates

/-!
# Polynomial inequalities for a single matrix and for its first two rows

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of a
trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive kets,
taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators cleared. The
chain has triples `X, Y` of link quanta for the two orientations of a closed circuit, and the
determinant creator of `A` occurs `t` times for `M_A` and `t + 1` times for `M_B`.

The diagonal entry of `M_s` is `d_s(X, Y) = siteValue s X Y t`, the entry for one step is
`-V(X) p_s(X, Y)` with `V(X) = X₀ X₁ X₂` and `p_s(X, Y) = edgeValue s X Y t`, and
`m_s(X, Y) = colMass s X Y t` is the sum of the absolute values of a column. Let
`H(X, Y) = ∏_i (t + 3 + Σ_{k ≠ i} (X_k + Y_k))` (`unitScale`), and let `s'` be the species other
than `s`.

## Main results

For real `x, y, t ≥ 0`:

* `LGT.SU3Vertex.LoopChart.Shooting.loss_pos`: `m_s(x, y) < 2 d_s(x, y)`, that is, the diagonal
  entry exceeds the sum of the other absolute values.
* `LGT.SU3Vertex.LoopChart.Shooting.initial_pos`:
  `d_{s'}(x, y + 2) + (H(x, y + 2)/2)² < p_s(x + 2, y) p_{s'}(x + 1, y + 1)`.
* `LGT.SU3Vertex.LoopChart.Shooting.edge_margin`: if `x` and `y` are nondecreasing, then
  `7 H(x, y) < 8 p_s(x, y)`.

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

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

section Tests

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

/-- `2 d_s(x, y) - m_s(x, y)`, a lower bound for the sum of a column of `M_s`. -/
def loss := 2 * siteValue s x y t - colMass s x y t

/-- `4 (p_s(x + 2, y) p_{s'}(x + 1, y + 1) - d_{s'}(x, y + 2)) - H(x, y + 2)²`. -/
def initial :=
  let h := unitScale x (y + 1 + 1) t
  (2 + 2 : R) * (edgeValue s (x + 1 + 1) y t * edgeValue (!s) (x + 1) (y + 1) t -
    siteValue (!s) x (y + 1 + 1) t) - h * h

/-- `8 p_s(x, y) - 7 H(x, y)`. -/
def margin :=
  2 * (2 + 2 : R) * edgeValue s x y t - (2 + 2 + 2 + 1 : R) * unitScale x y t

end Tests

variable (s : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

/-- All coefficients of `loss - 1` are nonnegative. -/
theorem loss_check :
    short.input (loss s inputX inputY inputT - 1) = true := by
  cases s <;> decide +kernel

/-- All coefficients of `initial - 1` are nonnegative. -/
theorem initial_check :
    short.input (initial s inputX inputY inputT - 1) = true := by
  cases s <;> decide +kernel

/-- All coefficients of `margin - 1`, at the partial sums of two triples, are nonnegative. -/
theorem margin_check :
    short.input (margin s (stages inputX) (stages inputY) inputT - 1) = true := by
  cases s <;> decide +kernel

/-- **Column dominance.** The sum of the absolute values of a column is less than twice the
diagonal entry, for real `x, y, t ≥ 0`. -/
theorem loss_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    colMass s x y t < 2 * siteValue s x y t := by
  have he : (loss s inputX inputY inputT).value (inputs x y t) = loss s x y t := by
    cases s <;> rfl
  exact sub_pos.mp (he ▸ Grid.pos short_good (loss_check s) _ (inputs_nonneg hx hy ht) :
    0 < loss s x y t)

/-- `d_{s'}(x, y + 2) + (H(x, y + 2)/2)² < p_s(x + 2, y) p_{s'}(x + 1, y + 1)` for real
`x, y, t ≥ 0`, where `s'` is the species other than `s`. -/
theorem initial_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    siteValue (!s) x (y + 1 + 1) t + (unitScale x (y + 1 + 1) t / 2) ^ 2 <
      edgeValue s (x + 1 + 1) y t * edgeValue (!s) (x + 1) (y + 1) t := by
  have he : (initial s inputX inputY inputT).value (inputs x y t) = initial s x y t := by
    cases s <;> rfl
  have hm := Grid.pos short_good (initial_check s) _ (inputs_nonneg hx hy ht)
  rw [he, initial] at hm
  dsimp only at hm
  linarith only [hm]

/-- `7 H(x, y) < 8 p_s(x, y)` for nondecreasing triples `x, y ≥ 0` and `t ≥ 0`. -/
theorem edge_margin (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ho : InOrder x) (ho' : InOrder y) :
    7 * unitScale x y t < 8 * edgeValue s x y t := by
  obtain ⟨a, ha, rfl⟩ := ho.exists_stages hx
  obtain ⟨b, hb, rfl⟩ := ho'.exists_stages hy
  have he : (margin s (stages inputX) (stages inputY) inputT).value (inputs a b t) =
      margin s (stages a) (stages b) t := by cases s <;> rfl
  have hm := Grid.pos short_good (margin_check s) _ (inputs_nonneg ha hb ht)
  rw [he, margin] at hm
  linarith only [hm]

end LGT.SU3Vertex.LoopChart.Shooting

end

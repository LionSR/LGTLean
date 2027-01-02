/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# The column estimate for ordered link quanta

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of a
trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive kets,
taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators cleared. The
chain has triples `X, Y` of link quanta for the two orientations of a closed circuit, and the
determinant creator of `A` occurs `t` times for `M_A` and `t + 1` times for `M_B`.

Let `m_s(X, Y, t)` be the sum of the absolute values of a column of `M_s` (`colMass`),
`H = ∏_i (t + 3 + Σ_{k ≠ i} (X_k + Y_k))` (`unitScale`), `Z = 3 + Σ_i (X_i + Y_i)`, and
`α_A = Z + t`, `α_B = Z + 4t` (`tilt`).

## Main result

`LGT.SU3Vertex.LoopChart.colSlack_stages`: if `X` and `Y` are nondecreasing triples of nonnegative
real numbers and `t ≥ 0`, then `4 α_s m_s ≤ H² α_{s'}`, where `s'` is the species other than `s`.

A nondecreasing triple is written as `(u₀, u₀ + u₁, u₀ + u₁ + u₂)` with `u ≥ 0` (`stages u`). In
the variables `u` of `X`, `v` of `Y`, and `t`, all coefficients of the difference of the two sides
are nonnegative for `s = B`. For `s = A` this holds after the nonnegative term
`(u₂ + v₂)(u₂² - v₂²)² t²` (`restSquare`) is subtracted. The coefficients are tested in the kernel
by `Expr.check`. The general case is reduced to this one in `ColumnBound.lean`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- The triple `(x₀, x₀ + x₁, x₀ + x₁ + x₂)` of partial sums. -/
def stages {R : Type*} [Add R] (x : Fin 3 → R) : Fin 3 → R :=
  ![x 0, x 0 + x 1, x 0 + x 1 + x 2]

/-- The expression `(x + y)(x² - y²)² t²`, which is nonnegative for `x, y ≥ 0`. -/
def restSquare {R : Type*} [Add R] [Sub R] [Mul R] (x y t : R) :=
  (x + y) * (x * x - y * y) * (x * x - y * y) * t * t

/-- The difference `H² α_{s'} - 4 α_s m_s` at the partial sums of `x` and `y`, minus
`restSquare x₂ y₂ t` if `s` is the species `A`. -/
def orderedSlack {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2] (s : Bool)
    (x y : Fin 3 → R) (t : R) :=
  let b := colSlack s (stages x) (stages y) t
  if s then b else b - restSquare (x 2) (y 2) t

/-- The polynomials `orderedSlack` have no negative coefficients. -/
theorem orderedSlack_check (s : Bool) :
    (orderedSlack s inputX inputY inputT).check 26 = true := by
  cases s <;> decide +kernel

/-- **Column estimate for ordered triples.** `4 α_s m_s ≤ H² α_{s'}` at the partial sums of two
triples `x, y ≥ 0` and `t ≥ 0`. -/
theorem colSlack_stages (s : Bool) {x y : Fin 3 → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ colSlack s (stages x) (stages y) t := by
  have he : (orderedSlack s inputX inputY inputT).value (inputs x y t) = orderedSlack s x y t := by
    cases s <;> rfl
  have h := Expr.nonneg _ (orderedSlack_check s) _ (inputs_nonneg hx hy ht)
  rw [he, orderedSlack] at h
  dsimp only at h
  split at h
  · exact h
  · have hr : 0 ≤ restSquare (x 2) (y 2) t := by
      unfold restSquare
      rw [mul_assoc (x 2 + y 2)]
      exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (hx 2) (hy 2))
        (mul_self_nonneg _)) ht) ht
    exact hr.trans (sub_nonneg.mp h)

end LGT.SU3Vertex.LoopChart

end

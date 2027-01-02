/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.QuadraticModes

/-!
# Rescaling a quadratic spectral equation

Let `X = diag(x)` and `Y` be real square matrices, and let the columns `Z_j` of `Z` satisfy
`2 d Y Z_j = (d X² + u_j X + v_j) Z_j` (`ManyBody.CommutingPencil.QuadraticModes x Y Z d u v`). This
file rewrites the equations for the matrix `z³ (ρ Y - X²)` in place of `Y`, where `z` and `ρ` are
real parameters. Apart from `z` itself, the coefficients then involve only the rescaled data `z² ρ`,
`z d`, `z² x i`, `z³ u_j` and `z⁵ v_j`. The computation is a step of the continuation argument in
`docs/conjectures/seventh_casimir.md`.

## Main definitions

* `ManyBody.CommutingPencil.modeCoefficient`: the coefficient of the rescaled equation.

## Main results

* `ManyBody.CommutingPencil.QuadraticModes.rescale`: the rescaled equation.
-/

open Matrix

noncomputable section

namespace ManyBody.CommutingPencil

/-- The polynomial `r (d x² + u x + v) - 2 z² d x²` in the (rescaled) variables `r, d, x, u, v`. -/
def modeCoefficient (z r d x u v : ℝ) : ℝ :=
  r * (d * x ^ 2 + u * x + v) - 2 * z ^ 2 * d * x ^ 2

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {Y : Matrix ι ι ℝ} {x : ι → ℝ} {Z : Matrix ι κ ℝ} {d : ℝ} {u v : κ → ℝ}

/-- If `2 d Y Z_j = (d X² + u_j X + v_j) Z_j` with `X = diag(x)`, then for all real `z` and `ρ`
`c_{ij} Z i j = 2 (z d) z³ ((z³ (ρ Y - X²)) Z) i j`, where `c_{ij}` is `modeCoefficient z` at the
rescaled values `z² ρ`, `z d`, `z² x i`, `z³ u_j`, `z⁵ v_j`. -/
theorem QuadraticModes.rescale (h : QuadraticModes x Y Z d u v)
    (z ρ : ℝ) (i : ι) (j : κ) :
    modeCoefficient z (z ^ 2 * ρ) (z * d) (z ^ 2 * x i) (z ^ 3 * u j) (z ^ 5 * v j) * Z i j =
      2 * (z * d) * z ^ 3 *
        ((z ^ 3 • (ρ • Y - diagonal (fun k ↦ x k ^ 2))) * Z) i j := by
  simp only [modeCoefficient, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_apply,
    Matrix.sub_apply, diagonal_mul, smul_eq_mul]
  linear_combination -z ^ 7 * ρ * h i j

end ManyBody.CommutingPencil

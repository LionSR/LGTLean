/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.QuadraticModes

/-!
# Rescaling quadratic spectral equations

For the continuation in `docs/conjectures/seventh_casimir.md`, replace a
companion `Y` by `z³(ρY - X²)`, where `X` is the diagonal of eigenvalues.
The resulting equations for the columns involve only the rescaled data.
-/

open Matrix

noncomputable section

namespace ManyBody.CommutingPencil

/-- Here `r,d,x,u,v` stand for the rescaled coefficients. -/
def modeCoefficient (z r d x u v : ℝ) : ℝ :=
  r * (d * x ^ 2 + u * x + v) - 2 * z ^ 2 * d * x ^ 2

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {Y : Matrix ι ι ℝ} {x : ι → ℝ} {Z : Matrix ι κ ℝ} {d : ℝ} {u v : κ → ℝ}

theorem QuadraticModes.rescale (h : QuadraticModes x Y Z d u v)
    (z ρ : ℝ) (i : ι) (j : κ) :
    modeCoefficient z (z ^ 2 * ρ) (z * d) (z ^ 2 * x i) (z ^ 3 * u j) (z ^ 5 * v j) * Z i j =
      2 * (z * d) * z ^ 3 *
        ((z ^ 3 • (ρ • Y - diagonal (fun k ↦ x k ^ 2))) * Z) i j := by
  simp only [modeCoefficient, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_apply,
    Matrix.sub_apply, diagonal_mul, smul_eq_mul]
  linear_combination -z ^ 7 * ρ * h i j

end ManyBody.CommutingPencil

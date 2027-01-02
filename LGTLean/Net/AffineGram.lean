/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms

/-!
# Affine functions of a Gram matrix

For a complex `I × J` matrix `B` and real numbers `x` and `y`, this file defines the Hermitian
matrix `x + y B Bᴴ` and computes its quadratic form, `Re ⟪v, (x + y B Bᴴ) v⟫ = x ‖v‖² + y ‖Bᴴ v‖²`.
The notation for forms is that of `LGTLean/Net/VectorForms.lean`: `formRe A v = Re (vᴴ A v)` and
`normSqSum v = ∑ i, |v i|²`.

## Main definitions

* `ManyBody.affineGram`: the matrix `x + y B Bᴴ`.

## Main results

* `ManyBody.formRe_affineGram`: its quadratic form.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype J] [DecidableEq I]

/-- The matrix `x + y B Bᴴ` for real numbers `x`, `y` and a rectangular matrix `B`. -/
def affineGram (x y : ℝ) (B : Matrix I J ℂ) : Matrix I I ℂ :=
  (x : ℂ) • 1 + (y : ℂ) • (B * Bᴴ)

theorem affineGram_apply (x y : ℝ) (B : Matrix I J ℂ) (i j : I) :
    affineGram x y B i j = (if i = j then (x : ℂ) else 0) +
      (y : ℂ) * ∑ k, B i k * starRingEnd ℂ (B j k) := by
  simp [affineGram, Matrix.mul_apply, Matrix.one_apply]

/-- The matrix `x + y B Bᴴ` is Hermitian. -/
theorem affineGram_hermitian (x y : ℝ) (B : Matrix I J ℂ) : (affineGram x y B).IsHermitian := by
  change (affineGram x y B)ᴴ = _
  simp [affineGram]

variable [Fintype I]

/-- `Re (vᴴ (x + y B Bᴴ) v) = x ‖v‖² + y ‖Bᴴ v‖²`. -/
theorem formRe_affineGram (x y : ℝ) (B : Matrix I J ℂ) (v : I → ℂ) :
    formRe (affineGram x y B) v = x * normSqSum v + y * normSqSum (Bᴴ *ᵥ v) := by
  rw [affineGram, ← formRe_gram B, formRe, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, normSqSum_eq, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  rfl

/-- The quadratic form of `x + y B Bᴴ` in coordinates:
`x ∑ i, |v i|² + y ∑ j, |∑ i, B i j * conj (v i)|²`. -/
theorem affineGram_form (x y : ℝ) (B : Matrix I J ℂ) (v : I → ℂ) :
    (∑ i, starRingEnd ℂ (v i) * (affineGram x y B *ᵥ v) i).re =
      x * ∑ i, ‖v i‖ ^ 2 + y * ∑ j, ‖∑ i, B i j * starRingEnd ℂ (v i)‖ ^ 2 := by
  change formRe _ _ = _
  rw [formRe_affineGram]
  have h : Bᴴ *ᵥ v = star (star v ᵥ* B) := by rw [star_vecMul, star_star]
  rw [h]
  simp only [normSqSum, Pi.star_apply, RCLike.norm_conj, vecMul, dotProduct,
    Complex.star_def, mul_comm]

end ManyBody

end

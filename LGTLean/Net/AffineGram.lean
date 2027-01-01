/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms

/-!
# A scalar plus a rectangular Gram matrix

The rectangular factor determines both the quadratic form and the
nonconstant part of the spectrum. This linear algebra belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype J] [DecidableEq I]

/-- A real scalar matrix plus a real multiple of the left Gram matrix. -/
def affineGram (x y : ℝ) (B : Matrix I J ℂ) : Matrix I I ℂ :=
  (x : ℂ) • 1 + (y : ℂ) • (B * Bᴴ)

theorem affineGram_apply (x y : ℝ) (B : Matrix I J ℂ) (i j : I) :
    affineGram x y B i j = (if i = j then (x : ℂ) else 0) +
      (y : ℂ) * ∑ k, B i k * starRingEnd ℂ (B j k) := by
  simp [affineGram, Matrix.mul_apply, Matrix.one_apply]

theorem affineGram_hermitian (x y : ℝ) (B : Matrix I J ℂ) : (affineGram x y B).IsHermitian := by
  change (affineGram x y B)ᴴ = _
  simp [affineGram]

variable [Fintype I]

theorem formRe_affineGram (x y : ℝ) (B : Matrix I J ℂ) (v : I → ℂ) :
    formRe (affineGram x y B) v = x * normSqSum v + y * normSqSum (Bᴴ *ᵥ v) := by
  rw [affineGram, ← formRe_gram B, formRe, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, normSqSum_eq, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  rfl

/-- The quadratic form is controlled by the norm on the smaller index type. -/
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

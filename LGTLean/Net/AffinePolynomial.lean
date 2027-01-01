/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AffineGram
import LGTLean.Net.RankOneDeterminant

/-!
# Characteristic polynomials of rectangular Gram matrices

Move the spectral parameter by the scalar term before applying
Sylvester's identity. The resulting polynomial identity works with
either ordering of the two sizes and at zero hopping strength.
This linear algebra belongs in QICLean.
-/

open Matrix Finset Polynomial

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem charpoly_shift (x : ℂ) (A : Matrix I I ℂ) :
    (x • (1 : Matrix I I ℂ) + A).charpoly = A.charpoly.comp (X - C x) := by
  have h : x • (1 : Matrix I I ℂ) + A = A - Matrix.scalar I (-x) := by
    rw [map_neg, sub_neg_eq_add, add_comm, Matrix.smul_one_eq_diagonal]
    rfl
  rw [h, Matrix.charpoly_sub_scalar, map_neg, sub_eq_add_neg]

/-- The exact reduction, as a polynomial identity with no division. -/
theorem affineGram_charpoly (x y : ℝ) (B : Matrix I J ℂ) :
    (X - C (x : ℂ)) ^ Fintype.card J * (affineGram x y B).charpoly =
      (X - C (x : ℂ)) ^ Fintype.card I * (affineGram x y Bᴴ).charpoly := by
  have h := congrArg (fun p : ℂ[X] ↦ p.comp (X - C (x : ℂ)))
    (Matrix.charpoly_mul_comm' ((y : ℂ) • B) Bᴴ)
  simp only [mul_comp, pow_comp, X_comp, Matrix.smul_mul, Matrix.mul_smul] at h
  simp only [affineGram, conjTranspose_conjTranspose, charpoly_shift]
  exact h

/-- Excess rows give exact scalar factors with multiplicities. -/
theorem affineGram_charpoly_of_le (x y : ℝ) (B : Matrix I J ℂ)
    (h : Fintype.card J ≤ Fintype.card I) :
    (affineGram x y B).charpoly =
      (X - C (x : ℂ)) ^ (Fintype.card I - Fintype.card J) * (affineGram x y Bᴴ).charpoly := by
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card J) (X_sub_C_ne_zero (x : ℂ)))
  rw [affineGram_charpoly, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

end ManyBody

end

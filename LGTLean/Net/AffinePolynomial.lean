/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AffineGram
import LGTLean.Net.RankOneDeterminant

/-!
# Characteristic polynomials of `x + y B Bᴴ` and `x + y Bᴴ B`

Let `B` be a complex matrix with the finite index sets `I` and `J`, let `x` and `y` be real, and let
`ManyBody.affineGram x y B` be the `I × I` matrix `x + y B Bᴴ`. Then

`(X - x) ^ |J| · charpoly (x + y B Bᴴ) = (X - x) ^ |I| · charpoly (x + y Bᴴ B)`.

So the two matrices have the same eigenvalues with multiplicity, apart from `x`. No assumption is
made on `y`, which may vanish, or on which of the two sets is larger. The proof shifts the variable
by `x` and uses Sylvester's identity for `charpoly (A B)` and `charpoly (B A)`.

## Main results

* `ManyBody.charpoly_shift`: the characteristic polynomial of `x + A`.
* `ManyBody.affineGram_charpoly`: the identity above.
* `ManyBody.affineGram_charpoly_of_le`: its quotient by a power of `X - x` for `|J| ≤ |I|`.
-/

open Matrix Finset Polynomial

noncomputable section

namespace ManyBody

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The characteristic polynomial of `x + A` is that of `A` at `X - x`. -/
theorem charpoly_shift (x : ℂ) (A : Matrix I I ℂ) :
    (x • (1 : Matrix I I ℂ) + A).charpoly = A.charpoly.comp (X - C x) := by
  have h : x • (1 : Matrix I I ℂ) + A = A - Matrix.scalar I (-x) := by
    rw [map_neg, sub_neg_eq_add, add_comm, Matrix.smul_one_eq_diagonal]
    rfl
  rw [h, Matrix.charpoly_sub_scalar, map_neg, sub_eq_add_neg]

/-- `(X - x) ^ |J| · charpoly (x + y B Bᴴ) = (X - x) ^ |I| · charpoly (x + y Bᴴ B)`. -/
theorem affineGram_charpoly (x y : ℝ) (B : Matrix I J ℂ) :
    (X - C (x : ℂ)) ^ Fintype.card J * (affineGram x y B).charpoly =
      (X - C (x : ℂ)) ^ Fintype.card I * (affineGram x y Bᴴ).charpoly := by
  have h := congrArg (fun p : ℂ[X] ↦ p.comp (X - C (x : ℂ)))
    (Matrix.charpoly_mul_comm' ((y : ℂ) • B) Bᴴ)
  simp only [mul_comp, pow_comp, X_comp, Matrix.smul_mul, Matrix.mul_smul] at h
  simp only [affineGram, conjTranspose_conjTranspose, charpoly_shift]
  exact h

/-- For `|J| ≤ |I|`, `charpoly (x + y B Bᴴ) = (X - x) ^ (|I| - |J|) · charpoly (x + y Bᴴ B)`. -/
theorem affineGram_charpoly_of_le (x y : ℝ) (B : Matrix I J ℂ)
    (h : Fintype.card J ≤ Fintype.card I) :
    (affineGram x y B).charpoly =
      (X - C (x : ℂ)) ^ (Fintype.card I - Fintype.card J) * (affineGram x y Bᴴ).charpoly := by
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card J) (X_sub_C_ne_zero (x : ℂ)))
  rw [affineGram_charpoly, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

end ManyBody

end

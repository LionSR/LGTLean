/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairGram
import LGTLean.Net.AffinePolynomial

/-!
# Characteristic polynomials of sum and difference matrices on pairs

Let `I` be a finite ordered set, `u : I → ℂ`, and let `PairIndex I` be the set of pairs `a < b` in
`I`. For a sign `s = ±1` the matrix `B = pairFactor s u` maps `v : I → ℂ` to the function
`(a, b) ↦ u b * v a + s * u a * v b` on the pairs. This file computes the characteristic polynomials
of `x + y B Bᴴ` (`ManyBody.affineGram x y B`) on the pairs and of `x + y Bᴴ B` on `I`, for real `x`
and `y`, with all multiplicities. Write `|u|² = ∑ i, |u i|²` (`ManyBody.normSqSum u`).

* For `s = -1` the matrix `x + y Bᴴ B` has the eigenvalue `x` once and `x + y |u|²` with the
  multiplicity `|I| - 1`.
* For `s = 1` the matrix `x + y Bᴴ B` is the diagonal matrix with entries `x + y (|u|² - 2 |u i|²)`
  plus the rank-one matrix `y u uᴴ`, up to complex conjugation. Its characteristic polynomial is the
  secular polynomial `∏ i, (X - d i) - ∑ i, w i ∏_{j ≠ i} (X - d j)` (`ManyBody.secular d w`) with
  `d i` the diagonal entries and `w i = y |u i|²`.

Passing from `Bᴴ B` to `B Bᴴ` only changes the multiplicity of the eigenvalue `x`.

## Main definitions

* `ManyBody.pairDiagonal`, `ManyBody.pairWeight`: the entries `d i` and `w i` above.

## Main results

* `ManyBody.charpoly_pair_sum`: the polynomial of `x + y B Bᴴ` for `s = 1`.
* `ManyBody.charpoly_pair_difference`: the polynomial of `x + y B Bᴴ` for `s = -1`.
-/

open Matrix Finset Polynomial

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The diagonal entries `x + y (|u|² - 2 |u i|²)` of the secular equation of the symmetric pair
matrix. -/
def pairDiagonal (x y : ℝ) (u : I → ℂ) (i : I) : ℂ :=
  ((x + y * (normSqSum u - 2 * ‖u i‖ ^ 2) : ℝ) : ℂ)

/-- The weights `y |u i|²` of the rank-one term in the secular equation of the symmetric pair
matrix. -/
def pairWeight (y : ℝ) (u : I → ℂ) (i : I) : ℂ := ((y * ‖u i‖ ^ 2 : ℝ) : ℂ)

/-- For `B = pairFactor 1 u`, the characteristic polynomial of `x + y Bᴴ B` on `I` is the secular
polynomial with the diagonal `x + y (|u|² - 2 |u i|²)` and the weights `y |u i|²`. -/
theorem charpoly_pair_sum_dual (x y : ℝ) (u : I → ℂ) :
    (affineGram x y (pairFactor 1 u)ᴴ).charpoly =
      secular (pairDiagonal x y u) (pairWeight y u) := by
  have h : affineGram x y (pairFactor 1 u)ᴴ = diagonal (pairDiagonal x y u) +
      vecMulVec (fun i ↦ (y : ℂ) * u i) (star u) := by
    rw [affineGram, conjTranspose_conjTranspose, pairFactor_gram (Or.inl rfl)]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [pairDiagonal, vecMulVec]
      ring
    · simp [hij, vecMulVec, mul_assoc]
  rw [h, charpoly_diagonal_add_vecMulVec]
  congr 1
  funext i
  simp only [pairWeight, Pi.star_apply, mul_assoc, Complex.star_def, Complex.mul_conj',
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- For `B = pairFactor 1 u` and at least as many pairs as elements of `I`, the characteristic
polynomial of `x + y B Bᴴ` is `(X - x) ^ (#pairs - |I|)` times the secular polynomial with the
diagonal `x + y (|u|² - 2 |u i|²)` and the weights `y |u i|²`, which has degree `|I|`. -/
theorem charpoly_pair_sum (x y : ℝ) (u : I → ℂ)
    (h : Fintype.card I ≤ Fintype.card (PairIndex I)) :
    (affineGram x y (pairFactor 1 u)).charpoly =
      (X - C (x : ℂ)) ^ (Fintype.card (PairIndex I) - Fintype.card I) *
        secular (pairDiagonal x y u) (pairWeight y u) := by
  rw [affineGram_charpoly_of_le x y _ h, charpoly_pair_sum_dual]

/-- For `B = pairFactor (-1) u` and `I` nonempty, the characteristic polynomial of `x + y Bᴴ B` on
`I` is `(X - x) (X - (x + y |u|²)) ^ (|I| - 1)`. -/
theorem charpoly_pair_difference_dual (x y : ℝ) (u : I → ℂ) (h : 1 ≤ Fintype.card I) :
    (affineGram x y (pairFactor (-1) u)ᴴ).charpoly =
      (X - C (x : ℂ)) * (X - C ((x + y * normSqSum u : ℝ) : ℂ)) ^ (Fintype.card I - 1) := by
  let v := fun i ↦ -(y : ℂ) * u i
  let z : ℂ := ((x + y * normSqSum u : ℝ) : ℂ)
  have h1 : affineGram x y (pairFactor (-1) u)ᴴ = z • 1 + vecMulVec v (star u) := by
    rw [affineGram, conjTranspose_conjTranspose, pairFactor_gram (Or.inr rfl)]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [z, v, vecMulVec]
      ring
    · simp [hij, v, vecMulVec, mul_assoc]
  have h2 : v ⬝ᵥ star u = (x : ℂ) - z := by
    simp only [v, dotProduct, Pi.star_apply, Complex.star_def, mul_assoc, Complex.mul_conj',
      ← mul_sum, z, normSqSum, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_pow]
    ring
  have h3 : (X : ℂ[X]) ^ Fintype.card I = X * X ^ (Fintype.card I - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h]
  rw [h1, charpoly_shift, Matrix.charpoly_vecMulVec, h2, h3, Polynomial.smul_eq_C_mul,
    Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_mul_comp, Polynomial.X_comp,
    Polynomial.X_pow_comp, map_sub]
  change _ = (X - C (x : ℂ)) * (X - C z) ^ (Fintype.card I - 1)
  ring

/-- **The antisymmetric pair matrix.** For `B = pairFactor (-1) u`, `I` nonempty and at least
`|I| - 1` pairs, the characteristic polynomial of `x + y B Bᴴ` is
`(X - x) ^ (#pairs - (|I| - 1)) * (X - (x + y |u|²)) ^ (|I| - 1)`. The case `u = 0` is included. -/
theorem charpoly_pair_difference (x y : ℝ) (u : I → ℂ) (h : 1 ≤ Fintype.card I)
    (hp : Fintype.card I - 1 ≤ Fintype.card (PairIndex I)) :
    (affineGram x y (pairFactor (-1) u)).charpoly =
      (X - C (x : ℂ)) ^ (Fintype.card (PairIndex I) - (Fintype.card I - 1)) *
        (X - C ((x + y * normSqSum u : ℝ) : ℂ)) ^ (Fintype.card I - 1) := by
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card I) (X_sub_C_ne_zero (x : ℂ)))
  rw [affineGram_charpoly, charpoly_pair_difference_dual x y u h, ← mul_assoc,
    ← pow_succ, ← mul_assoc, ← pow_add]
  congr 2
  omega

end ManyBody

end

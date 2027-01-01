/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairGram
import LGTLean.Net.AffinePolynomial

/-!
# Closed spectral reduction for sums and differences on pairs

The antisymmetric factor has only two squared singular values. The
symmetric factor reduces to one secular polynomial of the size of the
endpoint set. All statements retain multiplicities, including at zero.
These linear algebra identities belong in QICLean.
-/

open Matrix Finset Polynomial

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Diagonal before the rank-one update in the symmetric channel. -/
def pairDiagonal (x y : ℝ) (u : I → ℂ) (i : I) : ℂ :=
  ((x + y * (normSqSum u - 2 * ‖u i‖ ^ 2) : ℝ) : ℂ)

/-- Diagonal of the rank-one term in the symmetric channel. -/
def pairWeight (y : ℝ) (u : I → ℂ) (i : I) : ℂ := ((y * ‖u i‖ ^ 2 : ℝ) : ℂ)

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

/-- The order of the secular equation is the number of endpoints, with
an explicit scalar root for each extra pair. -/
theorem charpoly_pair_sum (x y : ℝ) (u : I → ℂ)
    (h : Fintype.card I ≤ Fintype.card (PairIndex I)) :
    (affineGram x y (pairFactor 1 u)).charpoly =
      (X - C (x : ℂ)) ^ (Fintype.card (PairIndex I) - Fintype.card I) *
        secular (pairDiagonal x y u) (pairWeight y u) := by
  rw [affineGram_charpoly_of_le x y _ h, charpoly_pair_sum_dual]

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

/-- **The two branches of the antisymmetric channel**, even when the
amplitudes vanish. The exponents add to the number of unordered pairs. -/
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

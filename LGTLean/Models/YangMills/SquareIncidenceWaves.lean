/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.PairWaveSpectrum
import LGTLean.Models.YangMills.SquareIncidence
import LGTLean.Reduction.BlochMatrix

/-!
# The spectra of the two Gram matrices of squares on a torus

On the torus `(ℤ/L)^D`, `L ≥ 2`, let `B` be the unsigned or the signed incidence matrix of links and
plaquettes (`squareIncidence L D false` or `true`, `SquareIncidence.lean`), and let `x, y` be real.
At a momentum `k` of the torus the matrix `x + y BᴴB` on the plaquettes becomes a matrix on the
`D (D - 1) / 2` planes (`blochMatrix`). With `Δ(k) = ∑_μ (2 - 2 cos k_μ)` (`laplaceWave`) its
eigenvalues, with multiplicity, are

* *signed*, `D ≥ 2`: `x + y Δ(k)`, with multiplicity `D - 1`, and `x` otherwise;
* *unsigned*, `D ≥ 3`: `x`, with multiplicity `D (D - 3) / 2`, and the roots of a polynomial of
  degree `D`, of the form of a secular equation for a diagonal matrix plus a matrix of rank one;
* *unsigned*, `D = 2`: `x + y (8 - Δ(k))`.

Period two is included, where distinct squares can have two common links. No gauge group enters.

*Proof.* At the momentum `k` the Gram matrices are `F Fᴴ`, where `F` has the row
`(1 ± e^{i k_ν}, ±(1 ± e^{i k_μ}))` for the plane `μ < ν`, and the nonzero eigenvalues of `F Fᴴ` and
of the `D × D` matrix `Fᴴ F` agree.

## Main results

* `LGT.YangMills.blochMatrix_squareIncidence_even`, `LGT.YangMills.blochMatrix_squareIncidence_odd`:
  the factorization.
* `LGT.YangMills.charpoly_squareIncidence_odd`, `LGT.YangMills.charpoly_squareIncidence_even`,
  `LGT.YangMills.charpoly_squareIncidence_even_two`: the characteristic polynomials.
-/

open Matrix ManyBody Polynomial

noncomputable section

namespace LGT.YangMills

variable {L D : ℕ} [NeZero L] [Fact (1 < L)]
  {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
  (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))

include hk

/-- At a momentum of the torus the Gram matrix of the unsigned incidence matrix is `F Fᴴ`, where the
row of the plane `μ < ν` of `F` has the entries `1 + e^{i k_ν}` at `μ` and `1 + e^{i k_μ}` at
`ν`. -/
theorem blochMatrix_squareIncidence_even :
    blochMatrix ((squareIncidence L D false)ᴴ * squareIncidence L D false) (fun μ ↦ k μ) =
      pairFactor 1 (plusWave k) * (pairFactor 1 (plusWave k))ᴴ := by
  ext q q'
  rw [blochMatrix_eq_of_addChar _ hk]
  simp only [squareIncidence_gram_even, faceLinks]
  simp_rw [Finset.inter_comm _ (hypercubicSquares L D (0, q')).2.links]
  rw [sum_addChar_mul_card_inter_links hk]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, linkWave_neg_ofReal]
  simp [linkWave, pairFactor, plusWave]

/-- At a momentum of the torus the Gram matrix of the signed incidence matrix is `F Fᴴ`, where the
row of the plane `μ < ν` of `F` has the entries `1 - e^{i k_ν}` at `μ` and `-(1 - e^{i k_μ})` at
`ν`. -/
theorem blochMatrix_squareIncidence_odd :
    blochMatrix ((squareIncidence L D true)ᴴ * squareIncidence L D true) (fun μ ↦ k μ) =
      pairFactor (-1) (minusWave k) * (pairFactor (-1) (minusWave k))ᴴ := by
  ext q q'
  rw [blochMatrix_eq_of_addChar _ hk]
  simp_rw [squareIncidence_gram_odd]
  rw [sum_boundaryGram hk]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    boundaryWave_neg_ofReal]
  simp [boundaryWave, pairFactor, minusWave]

/-- For `D ≥ 2` the matrix `x + y BᴴB` of the signed incidence matrix has at the momentum `k` the
eigenvalue `x + y ∑_μ (2 - 2 cos k_μ)` with multiplicity `D - 1` and the eigenvalue `x` with
multiplicity `D (D - 1) / 2 - (D - 1)`. If the two numbers are equal, the multiplicities add. -/
theorem charpoly_squareIncidence_odd (hD : 2 ≤ D) (x y : ℝ) :
    (blochMatrix (affineGram x y (squareIncidence L D true)ᴴ) (fun μ ↦ k μ)).charpoly =
      (X - C (x : ℂ)) ^ (D.choose 2 - (D - 1)) *
        (X - C ((x + y * laplaceWave k : ℝ) : ℂ)) ^ (D - 1) := by
  rw [affineGram, conjTranspose_conjTranspose, blochMatrix_affine,
    blochMatrix_squareIncidence_odd hk]
  exact charpoly_minusWave hD x y k

/-- For `D ≥ 3` the characteristic polynomial of `x + y BᴴB` for the unsigned incidence matrix is,
at the momentum `k`, `(X - x)^(D (D - 1) / 2 - D)` times a secular polynomial of degree `D`. -/
theorem charpoly_squareIncidence_even (hD : 3 ≤ D) (x y : ℝ) :
    (blochMatrix (affineGram x y (squareIncidence L D false)ᴴ) (fun μ ↦ k μ)).charpoly =
      (X - C (x : ℂ)) ^ (D.choose 2 - D) *
        secular (pairDiagonal x y (plusWave k)) (pairWeight y (plusWave k)) := by
  rw [affineGram, conjTranspose_conjTranspose, blochMatrix_affine,
    blochMatrix_squareIncidence_even hk]
  exact charpoly_plusWave hD x y k

omit hk in
/-- In two dimensions the matrix `x + y BᴴB` of the unsigned incidence matrix has at the momentum
`k` the single eigenvalue `x + y (8 - ∑_μ (2 - 2 cos k_μ))`. -/
theorem charpoly_squareIncidence_even_two {χ : AddChar (Fin 2 → ZMod L) ℂ} {k : Fin 2 → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (x y : ℝ) :
    (blochMatrix (affineGram x y (squareIncidence L 2 false)ᴴ) (fun μ ↦ k μ)).charpoly =
      X - C ((x + y * (8 - laplaceWave k) : ℝ) : ℂ) := by
  rw [affineGram, conjTranspose_conjTranspose, blochMatrix_affine,
    blochMatrix_squareIncidence_even hk]
  exact charpoly_plusWave_two x y k

end LGT.YangMills

end

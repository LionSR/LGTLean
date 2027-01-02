/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.PairWaveSpectrum
import LGTLean.Models.YangMills.SquareIncidence
import LGTLean.Reduction.BlochMatrix

/-!
# Exact spectra for the two square incidence matrices

At any momentum of a finite torus, the signed and unsigned Gram
matrices on squares reduce to matrices on directions. This includes
period two, where distinct squares can have two common links. The
formulas allow arbitrary real shifts and scales. They apply before
choosing a gauge group or the coefficients of a perturbative expansion.
-/

open Matrix ManyBody Polynomial

noncomputable section

namespace LGT.YangMills

variable {L D : ℕ} [NeZero L] [Fact (1 < L)]
  {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
  (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))

include hk

/-- The unsigned link Gram matrix at a torus momentum. -/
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

/-- The two minus signs in the oriented incidence cancel in the Gram matrix. -/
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

/-- **At most two odd energies per momentum**. The flat exponent counts
all excess face directions, including at a collision of the energies. -/
theorem charpoly_squareIncidence_odd (hD : 2 ≤ D) (x y : ℝ) :
    (blochMatrix (affineGram x y (squareIncidence L D true)ᴴ) (fun μ ↦ k μ)).charpoly =
      (X - C (x : ℂ)) ^ (D.choose 2 - (D - 1)) *
        (X - C ((x + y * laplaceWave k : ℝ) : ℂ)) ^ (D - 1) := by
  rw [affineGram, conjTranspose_conjTranspose, blochMatrix_affine,
    blochMatrix_squareIncidence_odd hk]
  exact charpoly_minusWave hD x y k

/-- **Only a degree-D secular polynomial** remains in the unsigned channel. -/
theorem charpoly_squareIncidence_even (hD : 3 ≤ D) (x y : ℝ) :
    (blochMatrix (affineGram x y (squareIncidence L D false)ᴴ) (fun μ ↦ k μ)).charpoly =
      (X - C (x : ℂ)) ^ (D.choose 2 - D) *
        secular (pairDiagonal x y (plusWave k)) (pairWeight y (plusWave k)) := by
  rw [affineGram, conjTranspose_conjTranspose, blochMatrix_affine,
    blochMatrix_squareIncidence_even hk]
  exact charpoly_plusWave hD x y k

omit hk in
/-- For a square lattice the single unsigned energy is complementary to
the oriented one after removing the common shift and scale. -/
theorem charpoly_squareIncidence_even_two {χ : AddChar (Fin 2 → ZMod L) ℂ} {k : Fin 2 → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (x y : ℝ) :
    (blochMatrix (affineGram x y (squareIncidence L 2 false)ᴴ) (fun μ ↦ k μ)).charpoly =
      X - C ((x + y * (8 - laplaceWave k) : ℝ) : ℂ) := by
  rw [affineGram, conjTranspose_conjTranspose, blochMatrix_affine,
    blochMatrix_squareIncidence_even hk]
  exact charpoly_plusWave_two x y k

end LGT.YangMills

end

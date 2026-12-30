/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SignedLinkWaves
import LGTLean.Net.ParityLift
import LGTLean.Net.AffineGram

/-!
# Fourier symbol of the second-order SU(3) band

The matrix has two parity blocks, each a scalar plus a Gram matrix
with one column per link direction. The symbol is entire in complex
momentum and Hermitian at real momentum. The exact Fourier identity at torus
momenta is in `GlueballParityThree`.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ}

/-- Size of the quadratic term at real coupling. -/
def scaleThree (a β : ℝ) := β ^ 2 / a

/-- Diagonal in the even sector before the unsigned link Gram matrix. -/
def evenCenter (D : ℕ) (a β : ℝ) :=
  16 / 3 * a + β + scaleThree a β * (13 / 40 - 11 / 612 * (8 * D - 16))

/-- Diagonal in the odd sector before the signed link Gram matrix. -/
def oddCenter (D : ℕ) (a β : ℝ) :=
  16 / 3 * a - β + scaleThree a β * (1 / 4 - 11 / 612 * (8 * D - 12) - 4 * (5 / 1224))

/-- Coefficient of the unsigned Gram matrix, with its sign. -/
def evenHopping (a β : ℝ) := -(11 / 612) * scaleThree a β

/-- Coefficient of the oriented boundary Gram matrix. -/
def oddHopping (a β : ℝ) := 5 / 1224 * scaleThree a β

/-- The even block through order two. -/
def evenThree (a β : ℝ) (k : Fin D → ℂ) : Matrix (Directions D) (Directions D) ℂ :=
  .of fun q q' ↦ (if q = q' then (evenCenter D a β : ℂ) else 0) +
    (evenHopping a β : ℂ) * ∑ μ, linkWave k μ q * linkWave (-k) μ q'

/-- The odd block through order two. -/
def oddThree (a β : ℝ) (k : Fin D → ℂ) : Matrix (Directions D) (Directions D) ℂ :=
  .of fun q q' ↦ (if q = q' then (oddCenter D a β : ℂ) else 0) +
    (oddHopping a β : ℂ) * ∑ μ, boundaryWave k μ q * boundaryWave (-k) μ q'

/-- The second-order prediction in the same coordinates as the exact Bloch matrix. -/
def blochThree (a β : ℝ) (k : Fin D → ℂ) :
    Matrix (Directions D × Bool) (Directions D × Bool) ℂ :=
  parityLift (evenThree a β k) (oddThree a β k)

theorem charpoly_blochThree (a β : ℝ) (k : Fin D → ℂ) :
    (blochThree a β k).charpoly = (evenThree a β k).charpoly * (oddThree a β k).charpoly :=
  charpoly_parityLift _ _

theorem continuous_blochThree (a β : ℝ) :
    Continuous (fun k : Fin D → ℂ ↦ blochThree a β k) := by
  have hGram (w : (Fin D → ℂ) → Fin D → Directions D → ℂ)
      (hw : ∀ μ q, Continuous fun k ↦ w k μ q) (q q' : Directions D) :
      Continuous fun k ↦ ∑ μ, w k μ q * w (-k) μ q' :=
    continuous_finsetSum _ fun μ _ ↦ (hw μ q).mul ((hw μ q').comp continuous_neg)
  have he (q q' : Directions D) : Continuous fun k ↦ evenThree a β k q q' :=
    continuous_const.add (continuous_const.mul
      (hGram linkWave (fun μ q ↦ by simp only [linkWave]; split_ifs <;> fun_prop) q q'))
  have ho (q q' : Directions D) : Continuous fun k ↦ oddThree a β k q q' :=
    continuous_const.add (continuous_const.mul
      (hGram boundaryWave (fun μ q ↦ by simp only [boundaryWave]; split_ifs <;> fun_prop) q q'))
  refine continuous_matrix fun i j ↦ ?_
  simp only [blochThree, parityLift, Matrix.of_apply, parityMix]
  split_ifs
  · exact ((he _ _).add (ho _ _)).div_const _
  · exact ((he _ _).add (ho _ _).neg).div_const _

theorem evenThree_eq_affineGram (a β : ℝ) (k : Fin D → ℝ) :
    (evenThree a β fun μ ↦ k μ) = affineGram (evenCenter D a β) (evenHopping a β)
      (Matrix.of fun q μ ↦ linkWave (fun ν ↦ k ν) μ q) := by
  ext q q'
  simp only [evenThree, affineGram_apply, Matrix.of_apply, linkWave_neg_ofReal]

theorem evenThree_hermitian (a β : ℝ) (k : Fin D → ℝ) :
    (evenThree a β fun μ ↦ k μ).IsHermitian := by
  rw [evenThree_eq_affineGram]
  exact affineGram_hermitian _ _ _

theorem oddThree_eq_affineGram (a β : ℝ) (k : Fin D → ℝ) :
    (oddThree a β fun μ ↦ k μ) = affineGram (oddCenter D a β) (oddHopping a β)
      (Matrix.of fun q μ ↦ boundaryWave (fun ν ↦ k ν) μ q) := by
  ext q q'
  simp only [oddThree, affineGram_apply, Matrix.of_apply, boundaryWave_neg_ofReal]

theorem oddThree_hermitian (a β : ℝ) (k : Fin D → ℝ) :
    (oddThree a β fun μ ↦ k μ).IsHermitian := by
  rw [oddThree_eq_affineGram]
  exact affineGram_hermitian _ _ _

theorem blochThree_hermitian (a β : ℝ) (k : Fin D → ℝ) :
    (blochThree a β fun μ ↦ k μ).IsHermitian :=
  parityLift_hermitian (evenThree_hermitian _ _ _) (oddThree_hermitian _ _ _)

end LGT.YangMills

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SignedLinkWaves
import LGTLean.Net.ParityLift
import LGTLean.Net.AffineGram

/-!
# The second-order matrix of one `SU(3)` glueball at a momentum

For `SU(3)` on the lattice `ℤ^D` with the Hamiltonian `a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, `β`
real, the one-glueball states are, at strong coupling, close to the states `tr U_p 1` of the
plaquettes. At the momentum `k` the Hamiltonian has on them, through the second order in `β`, a
matrix `blochThree a β k` indexed by the plane `μ < ν` (`Plane D`) and the orientation of a
plaquette. It is the direct sum of the even and the odd part under reversal of the orientation
(`parityLift`):

* `evenThree a β k = evenCenter + evenHopping · B₊ B₊ᴴ`,
* `oddThree a β k = oddCenter + oddHopping · B₋ B₋ᴴ`,

where `evenHopping = -(11/612) β² / a`, `oddHopping = (5/1224) β² / a`, and `B₊` (`linkWave`), `B₋`
(`boundaryWave`) are the unsigned and the signed incidence matrices of planes and link directions at
the momentum `k`. The elements are entire functions of complex `k`, and the matrices are Hermitian
for real `k`.

This file contains the definitions and their elementary properties. That `blochThree` is the Fourier
transform of the second-order matrix on the torus is proved in `GlueballParityThree`.

## Main definitions

* `LGT.YangMills.evenThree`, `LGT.YangMills.oddThree`, `LGT.YangMills.blochThree`: the two parts and
  the whole matrix.

## Main results

* `LGT.YangMills.charpoly_blochThree`: the characteristic polynomial is the product of those of the
  parts.
* `LGT.YangMills.blochThree_hermitian`: the matrix is Hermitian at real momenta.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ}

/-- The scale `β² / a` of the second order. -/
def scaleThree (a β : ℝ) := β ^ 2 / a

/-- The constant `16 a / 3 + β + (β² / a) (13/40 - (11/612) (8 D - 16))` of the even part, to which
a multiple of the unsigned Gram matrix is added. -/
def evenCenter (D : ℕ) (a β : ℝ) :=
  16 / 3 * a + β + scaleThree a β * (13 / 40 - 11 / 612 * (8 * D - 16))

/-- The constant `16 a / 3 - β + (β² / a) (1/4 - (11/612) (8 D - 12) - 4 · 5/1224)` of the odd part,
to which a multiple of the signed Gram matrix is added. -/
def oddCenter (D : ℕ) (a β : ℝ) :=
  16 / 3 * a - β + scaleThree a β * (1 / 4 - 11 / 612 * (8 * D - 12) - 4 * (5 / 1224))

/-- The coefficient `-(11/612) β² / a` of the unsigned Gram matrix in the even part. -/
def evenHopping (a β : ℝ) := -(11 / 612) * scaleThree a β

/-- The coefficient `(5/1224) β² / a` of the signed Gram matrix in the odd part. -/
def oddHopping (a β : ℝ) := 5 / 1224 * scaleThree a β

/-- The even part through the second order, `evenCenter + evenHopping · ∑_μ w_μ(k) w_μ(-k)ᵀ`, where
`w_μ(k)` is the unsigned incidence vector `linkWave k μ` of the planes. -/
def evenThree (a β : ℝ) (k : Fin D → ℂ) : Matrix (Plane D) (Plane D) ℂ :=
  .of fun q q' ↦ (if q = q' then (evenCenter D a β : ℂ) else 0) +
    (evenHopping a β : ℂ) * ∑ μ, linkWave k μ q * linkWave (-k) μ q'

/-- The odd part through the second order, `oddCenter + oddHopping · ∑_μ w_μ(k) w_μ(-k)ᵀ`, where
`w_μ(k)` is the signed incidence vector `boundaryWave k μ` of the planes. -/
def oddThree (a β : ℝ) (k : Fin D → ℂ) : Matrix (Plane D) (Plane D) ℂ :=
  .of fun q q' ↦ (if q = q' then (oddCenter D a β : ℂ) else 0) +
    (oddHopping a β : ℂ) * ∑ μ, boundaryWave k μ q * boundaryWave (-k) μ q'

/-- The matrix of one `SU(3)` glueball at the momentum `k` through the second order, indexed by the
plane and the orientation of a plaquette, with the even part `evenThree` and the odd part
`oddThree`. -/
def blochThree (a β : ℝ) (k : Fin D → ℂ) :
    Matrix (Plane D × Bool) (Plane D × Bool) ℂ :=
  parityLift (evenThree a β k) (oddThree a β k)

/-- The characteristic polynomial of `blochThree` is the product of those of the even and the odd
part. -/
theorem charpoly_blochThree (a β : ℝ) (k : Fin D → ℂ) :
    (blochThree a β k).charpoly = (evenThree a β k).charpoly * (oddThree a β k).charpoly :=
  charpoly_parityLift _ _

theorem continuous_blochThree (a β : ℝ) :
    Continuous (fun k : Fin D → ℂ ↦ blochThree a β k) := by
  have hGram (w : (Fin D → ℂ) → Fin D → Plane D → ℂ)
      (hw : ∀ μ q, Continuous fun k ↦ w k μ q) (q q' : Plane D) :
      Continuous fun k ↦ ∑ μ, w k μ q * w (-k) μ q' :=
    continuous_finsetSum _ fun μ _ ↦ (hw μ q).mul ((hw μ q').comp continuous_neg)
  have he (q q' : Plane D) : Continuous fun k ↦ evenThree a β k q q' :=
    continuous_const.add (continuous_const.mul
      (hGram linkWave (fun μ q ↦ by simp only [linkWave]; split_ifs <;> fun_prop) q q'))
  have ho (q q' : Plane D) : Continuous fun k ↦ oddThree a β k q q' :=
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

/-- At real momenta the second-order matrix is Hermitian. -/
theorem blochThree_hermitian (a β : ℝ) (k : Fin D → ℝ) :
    (blochThree a β fun μ ↦ k μ).IsHermitian :=
  parityLift_hermitian (evenThree_hermitian _ _ _) (oddThree_hermitian _ _ _)

end LGT.YangMills

end

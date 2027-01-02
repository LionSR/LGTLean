/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FourierThree
import LGTLean.Gauge.Lattices.PairWaveSpectrum
import LGTLean.Net.SecularFold

/-!
# The second-order energies of one `SU(3)` glueball at every momentum

*Setting.* For `SU(3)` on the lattice `ℤ^D` with the Hamiltonian
`a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, `β` real, the one-glueball states at the momentum `k` have a
matrix indexed by the plane and the orientation of a plaquette. Its expansion in `β` through the
second order, `blochThree a β k`, is the direct sum of the even and the odd part under reversal of
the orientation, `evenThree` and `oddThree`, indexed by the planes `μ < ν` (`FourierThree.lean`).
Each is a constant, `evenCenter` or `oddCenter`, plus a multiple of `B Bᴴ`, where `B` has one column
for every direction of a link.

At a real momentum `k` let `Δ(k) = ∑_μ (2 - 2 cos k_μ)` (`laplaceWave`). Of the `D (D - 1) / 2`
eigenvalues of each part, with algebraic multiplicity,

* *odd*, `D ≥ 2`: `D - 1` are `oddCenter + oddHopping · Δ(k)`, and all others are `oddCenter`;
* *even*, `D ≥ 3`: `D (D - 3) / 2` are `evenCenter`, and the others are the roots of a polynomial of
  degree `D`, the characteristic polynomial of the `D × D` matrix
  `evenCenter + evenHopping · B₊ᴴ B₊`, a diagonal matrix plus one of rank one;
* *even*, `D = 2`: the only one is `evenCenter + evenHopping · (8 - Δ(k))`.

These statements concern the second-order matrix, not the exact energies. Since the polynomial of
degree `D` has a form like a secular equation, it can be evaluated with one pass over the
directions.

## Main definitions

* `LGT.YangMills.oddMoving`: the energy `oddCenter + oddHopping · Δ(k)`.
* `LGT.YangMills.evenSecular`: the polynomial of degree `D`.

## Main results

* `LGT.YangMills.charpoly_oddThree`, `LGT.YangMills.charpoly_evenThree`,
  `LGT.YangMills.charpoly_evenThree_two`: the characteristic polynomials.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

open Polynomial

/-- The number of coordinate planes is `D (D - 1) / 2`. -/
theorem card_directions (D : ℕ) : Fintype.card (Plane D) = D.choose 2 :=
  card_pairIndex_fin D

/-- At real momenta the even part is `evenCenter + evenHopping · B₊ B₊ᴴ`, where the row of the plane
`μ < ν` of `B₊` has the entries `1 + e^{i k_ν}` at `μ` and `1 + e^{i k_μ}` at `ν`. -/
theorem evenThree_factor (a β : ℝ) (k : Fin D → ℝ) :
    (evenThree a β fun μ ↦ k μ) =
      affineGram (evenCenter D a β) (evenHopping a β) (pairFactor 1 (plusWave k)) := by
  rw [evenThree_eq_affineGram]
  congr 1
  ext q μ
  simp [linkWave, pairFactor, plusWave]

/-- At real momenta the odd part is `oddCenter + oddHopping · B₋ B₋ᴴ`, where the row of the plane
`μ < ν` of `B₋` has the entries `1 - e^{i k_ν}` at `μ` and `-(1 - e^{i k_μ})` at `ν`. -/
theorem oddThree_factor (a β : ℝ) (k : Fin D → ℝ) :
    (oddThree a β fun μ ↦ k μ) =
      affineGram (oddCenter D a β) (oddHopping a β) (pairFactor (-1) (minusWave k)) := by
  rw [oddThree_eq_affineGram]
  congr 1
  ext q μ
  simp [boundaryWave, pairFactor, minusWave]

/-- The energy `oddCenter + oddHopping · ∑_μ (2 - 2 cos k_μ)` of the odd states that depend on the
momentum, to the second order. -/
def oddMoving (a β : ℝ) (k : Fin D → ℝ) := oddCenter D a β + oddHopping a β * laplaceWave k

/-- The polynomial of degree `D` whose roots are the even energies other than `evenCenter`: the
characteristic polynomial of a diagonal `D × D` matrix plus a matrix of rank one. -/
def evenSecular (a β : ℝ) (k : Fin D → ℝ) : ℂ[X] :=
  secular (pairDiagonal (evenCenter D a β) (evenHopping a β) (plusWave k))
    (pairWeight (evenHopping a β) (plusWave k))

/-- The polynomial `evenSecular` is the characteristic polynomial of the Hermitian `D × D` matrix
`evenCenter + evenHopping · B₊ᴴ B₊`; in particular its roots are real. -/
theorem evenSecular_eq_charpoly (a β : ℝ) (k : Fin D → ℝ) :
    evenSecular a β k = (affineGram (evenCenter D a β) (evenHopping a β)
      (pairFactor 1 (plusWave k))ᴴ).charpoly :=
  (charpoly_pair_sum_dual _ _ _).symm

theorem natDegree_evenSecular (a β : ℝ) (k : Fin D → ℝ) :
    (evenSecular a β k).natDegree = D := by
  rw [evenSecular_eq_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- For `D ≥ 2` the odd part has the eigenvalue `oddMoving a β k` with multiplicity `D - 1` and the
eigenvalue `oddCenter` with multiplicity `D (D - 1) / 2 - (D - 1)`. The two coincide at `k = 0`. -/
theorem charpoly_oddThree (hD : 2 ≤ D) (a β : ℝ) (k : Fin D → ℝ) :
    (oddThree a β fun μ ↦ k μ).charpoly =
      (X - C (oddCenter D a β : ℂ)) ^ (D.choose 2 - (D - 1)) *
        (X - C (oddMoving a β k : ℂ)) ^ (D - 1) := by
  rw [oddThree_factor, charpoly_minusWave hD, oddMoving]

/-- For `D ≥ 3` the characteristic polynomial of the even part is
`(X - evenCenter)^(D (D - 1) / 2 - D)` times the polynomial `evenSecular` of degree `D`. -/
theorem charpoly_evenThree (hD : 3 ≤ D) (a β : ℝ) (k : Fin D → ℝ) :
    (evenThree a β fun μ ↦ k μ).charpoly =
      (X - C (evenCenter D a β : ℂ)) ^ (D.choose 2 - D) * evenSecular a β k := by
  rw [evenThree_factor, charpoly_plusWave hD, evenSecular]

/-- The only even energy in two dimensions,
`evenCenter + evenHopping · (8 - ∑_μ (2 - 2 cos k_μ))`. -/
def evenSquare (a β : ℝ) (k : Fin 2 → ℝ) :=
  evenCenter 2 a β + evenHopping a β * (8 - laplaceWave k)

/-- In two dimensions the even part is the number `evenSquare a β k`. -/
theorem charpoly_evenThree_two (a β : ℝ) (k : Fin 2 → ℝ) :
    (evenThree a β fun μ ↦ k μ).charpoly = X - C (evenSquare a β k : ℂ) := by
  rw [evenThree_factor, charpoly_plusWave_two, evenSquare]

/-- In two dimensions the second-order matrix has the two eigenvalues `evenSquare a β k` and
`oddMoving a β k`. -/
theorem charpoly_blochThree_two (a β : ℝ) (k : Fin 2 → ℝ) :
    (blochThree a β fun μ ↦ k μ).charpoly =
      (X - C (evenSquare a β k : ℂ)) * (X - C (oddMoving a β k : ℂ)) := by
  rw [charpoly_blochThree, charpoly_evenThree_two, charpoly_oddThree le_rfl]
  norm_num

/-- For `D ≥ 3` the value of the characteristic polynomial of `blochThree` at `z`, as a product of
two powers and of `secularValue`, a fold over the list of the `D` directions with two
accumulators. -/
theorem eval_charpoly_blochThree (hD : 3 ≤ D) (a β : ℝ) (k : Fin D → ℝ) (z : ℂ) :
    (blochThree a β fun μ ↦ k μ).charpoly.eval z =
      (z - evenCenter D a β) ^ (D.choose 2 - D) *
        secularValue (pairDiagonal (evenCenter D a β) (evenHopping a β) (plusWave k))
          (pairWeight (evenHopping a β) (plusWave k)) z (List.finRange D) *
        ((z - oddCenter D a β) ^ (D.choose 2 - (D - 1)) * (z - oddMoving a β k) ^ (D - 1)) := by
  rw [charpoly_blochThree, charpoly_evenThree hD, charpoly_oddThree (by omega),
    secularValue_eq _ _ _ (List.nodup_finRange D) List.mem_finRange]
  simp only [evenSecular, eval_mul, eval_pow, eval_sub, eval_X, eval_C]

end LGT.YangMills

end

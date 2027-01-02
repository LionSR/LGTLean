/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.PairWaves
import LGTLean.Net.PairPolynomial

/-!
# Characteristic polynomials of the incidence matrices of planes

For `k : Fin D → ℝ` let `u_μ = 1 + exp (i k_μ)` (`LGT.plusWave k`) and `w_μ = 1 - exp (i k_μ)`
(`LGT.minusWave k`), and let `Δ = ∑_μ (2 - 2 cos k_μ)` be the Fourier symbol of the lattice
Laplacian (`LGT.laplaceWave k`). Two matrices have the rows `q = (μ, ν)`, `μ < ν`, and the columns
the directions: `B₊` with the entries `u_ν` in the column `μ` and `u_μ` in the column `ν`, and `B₋`
with the entries `w_ν` in the column `μ` and `-w_μ` in the column `ν` (`ManyBody.pairFactor`). They
are the Fourier symbols of the incidence of plaquettes and links without and with signs. For real
`x`, `y` this file computes the characteristic polynomials of `x + y B Bᴴ`
(`ManyBody.affineGram x y B`), with all multiplicities:

* for `B₋` and `D ≥ 2`, `(X - x)^(C(D, 2) - (D - 1)) (X - x - y Δ)^(D - 1)`;
* for `B₊` and `D ≥ 3`, `(X - x)^(C(D, 2) - D)` times a polynomial of degree `D`, the
  characteristic polynomial of a diagonal matrix plus a matrix of rank one (`ManyBody.secular`);
* for `B₊` and `D = 2`, `X - x - y (8 - Δ)`.

## Main results

* `LGT.charpoly_minusWave` — the incidence with signs.
* `LGT.charpoly_plusWave`, `LGT.charpoly_plusWave_two` — the incidence without signs.
-/

open Matrix ManyBody Polynomial

noncomputable section

namespace LGT

variable {D : ℕ}

/-- There are `D (D - 1) / 2` pairs of directions `μ < ν`. -/
theorem card_pairIndex_fin (D : ℕ) : Fintype.card (PairIndex (Fin D)) = D.choose 2 := by
  unfold PairIndex
  rw [Nat.choose_two_right, ← two_mul_card_lt_pairs]
  omega

/-- For `D ≥ 2` the matrix `x + y B₋ B₋ᴴ` has the eigenvalue `x + y Δ` with multiplicity `D - 1`
and the eigenvalue `x` with multiplicity `C(D, 2) - (D - 1)`, where `Δ = ∑_μ (2 - 2 cos k_μ)`. For
`y Δ = 0` the two coincide. -/
theorem charpoly_minusWave (hD : 2 ≤ D) (x y : ℝ) (k : Fin D → ℝ) :
    (affineGram x y (pairFactor (-1) (minusWave k))).charpoly =
      (X - C (x : ℂ)) ^ (D.choose 2 - (D - 1)) *
        (X - C ((x + y * laplaceWave k : ℝ) : ℂ)) ^ (D - 1) := by
  have hp : D - 1 ≤ D.choose 2 := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_right (D - 1) hD
    omega
  rw [charpoly_pair_difference _ _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [card_pairIndex_fin, Fintype.card_fin]; exact hp), card_pairIndex_fin,
    Fintype.card_fin, normSqSum_minusWave]

/-- For `D ≥ 3` the characteristic polynomial of `x + y B₊ B₊ᴴ` is `(X - x)^(C(D, 2) - D)` times
the secular polynomial `∏_μ (X - d_μ) - ∑_μ y |u_μ|² ∏_{ν ≠ μ} (X - d_ν)`, where
`u_μ = 1 + exp (i k_μ)` and `d_μ = x + y (∑_ν |u_ν|² - 2 |u_μ|²)`. -/
theorem charpoly_plusWave (hD : 3 ≤ D) (x y : ℝ) (k : Fin D → ℝ) :
    (affineGram x y (pairFactor 1 (plusWave k))).charpoly =
      (X - C (x : ℂ)) ^ (D.choose 2 - D) *
        secular (pairDiagonal x y (plusWave k)) (pairWeight y (plusWave k)) := by
  have hp : D ≤ D.choose 2 := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_left D (show 2 ≤ D - 1 by omega)
    omega
  rw [charpoly_pair_sum _ _ _ (by rw [card_pairIndex_fin, Fintype.card_fin]; exact hp),
    card_pairIndex_fin, Fintype.card_fin]

/-- For `D = 2` there is one plane, and the only entry of `x + y B₊ B₊ᴴ` is `x + y (8 - Δ)`,
`Δ = ∑_μ (2 - 2 cos k_μ)`. -/
theorem charpoly_plusWave_two (x y : ℝ) (k : Fin 2 → ℝ) :
    (affineGram x y (pairFactor 1 (plusWave k))).charpoly =
      X - C ((x + y * (8 - laplaceWave k) : ℝ) : ℂ) := by
  let q : PairIndex (Fin 2) := ⟨(0, 1), by decide⟩
  have hq : ∀ r : PairIndex (Fin 2), r = q := by decide
  have h : affineGram x y (pairFactor 1 (plusWave k)) =
      diagonal fun _ ↦ ((x + y * (8 - laplaceWave k) : ℝ) : ℂ) := by
    ext i j
    rw [hq i, hq j, diagonal_apply_eq, affineGram_apply]
    have h1 := normSqSum_plusWave k
    norm_num at h1
    rw [← h1, normSqSum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [pairFactor, q, Complex.mul_conj', add_comm]
  rw [h, charpoly_diagonal, Finset.prod_const, Finset.card_univ, card_pairIndex_fin]
  norm_num

end LGT

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.PairWaves
import LGTLean.Net.PairPolynomial

/-!
# The two incidence spectra of the coordinate planes

For arbitrary real shift and scale the oriented spectrum requires only
the lattice Laplacian. The unsigned spectrum requires a secular polynomial
of degree D for D ≥ 3. Both formulas include all algebraic multiplicities,
also at degenerate momenta and at scale zero.
-/

open Matrix ManyBody Polynomial

noncomputable section

namespace LGT

variable {D : ℕ}

theorem card_pairIndex_fin (D : ℕ) : Fintype.card (PairIndex (Fin D)) = D.choose 2 := by
  unfold PairIndex
  rw [Nat.choose_two_right, ← two_mul_card_lt_pairs]
  omega

/-- The oriented wave has a single dispersive energy of multiplicity
D − 1. It meets the other branch at zero momentum. -/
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

/-- The nonconstant factor has one degree per coordinate direction. -/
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

/-- In dimension two the unsigned wave has just one energy. -/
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

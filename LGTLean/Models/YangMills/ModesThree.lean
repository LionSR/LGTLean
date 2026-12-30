/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FourierThree
import LGTLean.Gauge.Lattices.PairWaves
import LGTLean.Net.PairPolynomial
import LGTLean.Net.SecularFold

/-!
# SU(3) dispersion from one scalar and a degree-D secular polynomial

The signed boundary gives a branch with the lattice Laplacian
dispersion and a flat branch. The unsigned incidence matrix gives a
second flat branch and at most D other levels. Flatness here concerns
the second-order symbol. All formulas include algebraic multiplicities.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

open Polynomial

theorem card_directions (D : ℕ) : Fintype.card (Directions D) = D.choose 2 := by
  unfold Directions
  rw [Nat.choose_two_right, ← two_mul_card_lt_pairs]
  omega

private theorem pair_count (hD : 2 ≤ D) : D - 1 ≤ D.choose 2 := by
  rw [Nat.choose_two_right]
  have h := Nat.mul_le_mul_right (D - 1) hD
  omega

private theorem pair_count' (hD : 3 ≤ D) : D ≤ D.choose 2 := by
  rw [Nat.choose_two_right]
  have h := Nat.mul_le_mul_left D (show 2 ≤ D - 1 by omega)
  omega

theorem evenThree_factor (a β : ℝ) (k : Fin D → ℝ) :
    (evenThree a β fun μ ↦ k μ) =
      affineGram (evenCenter D a β) (evenHopping a β) (pairFactor 1 (plusWave k)) := by
  rw [evenThree_eq_affineGram]
  congr 1
  ext q μ
  simp [linkWave, pairFactor, plusWave]

theorem oddThree_factor (a β : ℝ) (k : Fin D → ℝ) :
    (oddThree a β fun μ ↦ k μ) =
      affineGram (oddCenter D a β) (oddHopping a β) (pairFactor (-1) (minusWave k)) := by
  rw [oddThree_eq_affineGram]
  congr 1
  ext q μ
  simp [boundaryWave, pairFactor, minusWave]

/-- The common energy of the moving odd modes to second order. -/
def oddMoving (a β : ℝ) (k : Fin D → ℝ) := oddCenter D a β + oddHopping a β * laplaceWave k

/-- The residual secular polynomial of the even block. -/
def evenSecular (a β : ℝ) (k : Fin D → ℝ) : ℂ[X] :=
  secular (pairDiagonal (evenCenter D a β) (evenHopping a β) (plusWave k))
    (pairWeight (evenHopping a β) (plusWave k))

/-- The degree-D polynomial is real-rooted, with a Hermitian witness. -/
theorem evenSecular_eq_charpoly (a β : ℝ) (k : Fin D → ℝ) :
    evenSecular a β k = (affineGram (evenCenter D a β) (evenHopping a β)
      (pairFactor 1 (plusWave k))ᴴ).charpoly :=
  (charpoly_pair_sum_dual _ _ _).symm

theorem natDegree_evenSecular (a β : ℝ) (k : Fin D → ℝ) :
    (evenSecular a β k).natDegree = D := by
  rw [evenSecular_eq_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- **D − 1 moving odd modes** and all the remaining odd modes flat to
second order. This holds even at zero momentum. -/
theorem charpoly_oddThree (hD : 2 ≤ D) (a β : ℝ) (k : Fin D → ℝ) :
    (oddThree a β fun μ ↦ k μ).charpoly =
      (X - C (oddCenter D a β : ℂ)) ^ (D.choose 2 - (D - 1)) *
        (X - C (oddMoving a β k : ℂ)) ^ (D - 1) := by
  have h : Fintype.card (PairIndex (Fin D)) = D.choose 2 := card_directions D
  rw [oddThree_factor, charpoly_pair_difference _ _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [h, Fintype.card_fin]; exact pair_count hD), h, Fintype.card_fin,
    normSqSum_minusWave, oddMoving]

/-- **At most D nonflat even modes** irrespective of the number of planes. -/
theorem charpoly_evenThree (hD : 3 ≤ D) (a β : ℝ) (k : Fin D → ℝ) :
    (evenThree a β fun μ ↦ k μ).charpoly =
      (X - C (evenCenter D a β : ℂ)) ^ (D.choose 2 - D) * evenSecular a β k := by
  have h : Fintype.card (PairIndex (Fin D)) = D.choose 2 := card_directions D
  rw [evenThree_factor, charpoly_pair_sum _ _ _
    (by rw [h, Fintype.card_fin]; exact pair_count' hD), h, Fintype.card_fin, evenSecular]

/-- In two dimensions the even block has just one eigenvalue. -/
def evenSquare (a β : ℝ) (k : Fin 2 → ℝ) :=
  evenCenter 2 a β + evenHopping a β * (8 - laplaceWave k)

theorem charpoly_evenThree_two (a β : ℝ) (k : Fin 2 → ℝ) :
    (evenThree a β fun μ ↦ k μ).charpoly = X - C (evenSquare a β k : ℂ) := by
  let q : Directions 2 := ⟨(0, 1), by decide⟩
  have hq : ∀ r : Directions 2, r = q := by decide
  have h : (evenThree a β fun μ ↦ k μ) = diagonal fun _ ↦ (evenSquare a β k : ℂ) := by
    ext i j
    rw [hq i, hq j, diagonal_apply_eq, evenThree_factor, affineGram_apply, evenSquare]
    have h1 := normSqSum_plusWave k
    norm_num at h1
    rw [← h1, normSqSum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [pairFactor, q, Complex.mul_conj', add_comm]
  rw [h, charpoly_diagonal, prod_const, card_univ, card_directions]
  norm_num

theorem charpoly_blochThree_two (a β : ℝ) (k : Fin 2 → ℝ) :
    (blochThree a β fun μ ↦ k μ).charpoly =
      (X - C (evenSquare a β k : ℂ)) * (X - C (oddMoving a β k : ℂ)) := by
  rw [charpoly_blochThree, charpoly_evenThree_two, charpoly_oddThree le_rfl]
  norm_num

/-- **Linear arithmetic work per evaluation**. The finite list has length
D, its two accumulators are updated by `secularStep`. The scalar powers
and the shared sums can also be evaluated in linear work. -/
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

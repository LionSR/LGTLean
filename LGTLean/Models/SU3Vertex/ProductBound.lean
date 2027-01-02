/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ScaleEstimates
import LGTLean.Models.SU3Vertex.SecondLevel
import LGTLean.Net.InversePositive.ColumnEstimate
import LGTLean.Net.InversePositive.FiveColumn

/-!
# An upper bound for the eigenvalues of the integer product

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The nonzero spectrum of the seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` on the sector with
`n + 2` kets is that of `M_A M_B / (H_A H_B)`. Here `M_s = Q.mat s n t`, of order `n + 1`, is the
matrix of `T_s T_s†` in the signed kets `(-1)^j k_j` with excess `t` for `s = false` (`A`) and
`t + 1` for `s = true` (`B`), multiplied by the number `H_s = Q.scale s n t` that clears the
denominators. Put `V(X) = X₀ X₁ X₂` (`volume`), `d_s = center s`, `p_s = adjacent s`. The nonzero
entries of column `j`, where `X = x + j` and `Y = y + n - j`, are

    row j: d_s(X, Y),   row j - 1: -V(X) p_s(X, Y),   row j - 2: -V(X) V(X - 1),
                        row j + 1: -V(Y) p_s(Y, X),   row j + 2: -V(Y) V(Y - 1).

Let `T = H_B/2` (`Q.stepScale n t`), `Z = 3 + 3n + Σ_i (x_i + y_i)`, and `α_A = Z + t`,
`α_B = Z + 4t` (`Q.factorWeight s n t`).

## Main results

Let `s'` be the species other than `s`.

* `LGT.SU3Vertex.LoopChart.LoopChain.abs_col`: the sum of the absolute values of a column of `M_s`
  is at most the value of the polynomial `colMass s` at its triples.
* `LGT.SU3Vertex.LoopChart.LoopChain.columns`: every such sum is at most `T² α_{s'} / α_s`.
* `LGT.SU3Vertex.LoopChart.LoopChain.product_bound`: every real eigenvalue `r` of `M_A M_B`
  satisfies `|r| ≤ T⁴`.

In the last statement the two quotients cancel. The theorems take the Perron–Frobenius theorem for
order `n + 1` as the argument `pf` (proved as `ManyBody.InversePositive.perronFor`); it gives
positive diagonal entries.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

open Matrix ManyBody.InversePositive

/-- `V(x) V(x - 1)` with the truncated subtraction of `ℕ` equals the product with the subtraction
of `ℝ`, since `V(x) = 0` if an entry of `x` is zero. -/
theorem volume_pred (x : Fin 3 → ℕ) :
    (secondSize x : ℝ) = volume (counts x) * volume (counts x - 1) := by
  by_cases h : ∀ i, 0 < x i
  · have he : (counts (x - 1) : Fin 3 → ℝ) = counts x - 1 := by
      ext i
      change ((x i - 1 : ℕ) : ℝ) = (x i : ℝ) - 1
      rw [Nat.cast_sub (show 1 ≤ x i from h i), Nat.cast_one]
    rw [secondSize, he]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [secondSize, volume_zero x (Nat.eq_zero_of_le_zero hi), zero_mul, zero_mul]

/-- At natural numbers, `colMass s` is the sum of the diagonal entry and the four off-diagonal
magnitudes of a column of `M_s`. -/
theorem colMass_eq (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    colMass s (counts x) (counts y) (t : ℝ) =
      center s x y t + (firstEntry s x y t + secondSize x) +
        (firstEntry s y x t + secondSize y) := by
  rw [colMass, edgeValue_counts, edgeValue_counts, siteValue_counts, firstEntry,
    firstEntry, volume_pred, volume_pred]
  ring

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The numbers `α_A = Z + t` and `α_B = Z + 4t`, where `Z` is three plus the number of link quanta
`Σ_i (X_i + Y_i)` of each ket. -/
def factorWeight : ℝ := tilt s (counts (rise Q.x n)) (counts Q.y) (t : ℝ)

/-- `α_s > 0`. -/
theorem factorWeight_pos : 0 < Q.factorWeight s n t := by
  unfold factorWeight
  apply tilt_pos s (counts_nonneg _) (counts_nonneg _)
  positivity

/-- The number `α_s` can be computed from the triples of any column `j ≤ n`. -/
theorem factorWeight_eq {j : ℕ} (hj : j ≤ n) :
    Q.factorWeight s n t =
      tilt s (counts (rise Q.x j)) (counts (rise Q.y (n - j))) (t : ℝ) := by
  simp only [factorWeight, tilt, counts, rise, Nat.cast_add, Nat.cast_sub hj]
  split <;> ring

/-- The sum of the absolute values of column `j` of `M_s` is at most `colMass s` at the triples
`x + j`, `y + n - j`. -/
theorem abs_col (pf : PerronFor (Fin (n + 1))) (j : Fin (n + 1)) :
    ∑ i, |(Q.mat s n t i j : ℝ)| ≤
      colMass s (counts (rise Q.x j.val)) (counts (rise Q.y (n - j.val))) (t : ℝ) := by
  have h := (Q.connected s n t).diag_pos (Q.positiveRoots s n t) pf j
  rw [diagonal] at h
  rw [colMass_eq]
  exact abs_column_le j h.le (firstEntry_nonneg _ _ _ _) (secondSize_nonneg _)
    (firstEntry_nonneg _ _ _ _) (secondSize_nonneg _)

/-- `α_s Σ_i |M_s(i, j)| ≤ T² α_{s'}` for every column `j`, where `s'` is the species other than
`s`. -/
theorem columns (pf : PerronFor (Fin (n + 1))) :
    Columns (Q.mat s n t) (Q.factorWeight s n t) (Q.factorWeight (!s) n t)
      (Q.stepScale n t ^ 2) := by
  intro j
  apply (mul_le_mul_of_nonneg_left (Q.abs_col s n t pf j) (Q.factorWeight_pos s n t).le).trans
  have hj : j.val ≤ n := by omega
  rw [Q.factorWeight_eq s n t hj, Q.factorWeight_eq (!s) n t hj, Q.stepScale_eq n t hj]
  linarith only [colMass_bound s (counts_nonneg (rise Q.x j.val))
    (counts_nonneg (rise Q.y (n - j.val))) (Nat.cast_nonneg t)]

/-- **Bound for the eigenvalues.** Every real eigenvalue `r` of `M_A M_B` with a real eigenvector
satisfies `|r| ≤ T⁴`. -/
theorem product_bound (pf : PerronFor (Fin (n + 1))) {v : Fin (n + 1) → ℝ}
    {r : ℝ} (hv : v ≠ 0) (he : Q.product n t *ᵥ v = r • v) :
    |r| ≤ (Q.stepScale n t ^ 2) ^ 2 :=
  (Q.columns false n t pf).product_le (Q.columns true n t pf)
    (Q.factorWeight_pos _ _ _) (Q.factorWeight_pos _ _ _) (sq_nonneg _) hv he

end LoopChain

end LGT.SU3Vertex.LoopChart

end

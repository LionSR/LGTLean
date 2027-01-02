/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BackwardEstimate

/-!
# Bounds for the entries two and three places below the diagonal of the shifted matrix

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The nonzero spectrum of the seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` on the sector with
`n + 2` kets is that of `M_A M_B / (H_A H_B)`. Here `M_s = Q.mat s n t`, of order `n + 1`, is the
matrix of `T_s T_s†` in the signed kets `(-1)^j k_j` (`s = false` for `A`, `true` for `B`),
multiplied by the number `H_s = Q.scale s n t` that clears the denominators. Put `V(X) = X₀ X₁ X₂`
(`volume`), `d_s = center s`, `p_s = adjacent s`. The nonzero entries of column `j`, where
`X = x + j` and `Y = y + n - j`, are

    row j: d_s(X, Y),   row j - 1: -V(X) p_s(X, Y),   row j - 2: -V(X) V(X - 1),
                        row j + 1: -V(Y) p_s(Y, X),   row j + 2: -V(Y) V(Y - 1).

Let `M̃_s` (`Q.weighted s n t`) have the entries `M_s(i, j) w_j / w_i`, where `w_0 = 1`,
`w_{i+1} = T w_i / V(x + i + 1)` and `T = H_B/2`, and let `K` be the matrix of order `n` obtained
from `M̃_s` by deleting the last row and the first column, `K(j, i) = M̃_s(j, i + 1)`. The entries
of `M̃_s` below the diagonal, except those in the last row, are the `K(j, i)` with `j = i + 2` or
`j = i + 3`.

## Main results

Put `e_s(X, Y) = V(X) p_s(X, Y)` (`firstEntry s`).

* `LGT.SU3Vertex.LoopChart.firstEntry_mono`: `e_s(x + a, y + b)` is nondecreasing in `a` and `b`.
* `LGT.SU3Vertex.LoopChart.LoopChain.backward_bands`: for `j = i + 2` or `j = i + 3`, `|K(j, i)|`
  is at most `R_i/4` and at most `L_j/4`, where

    R_i = e_s(y + n - i, x + i + 2),   L_j = e_s(y + n - j + 1, x + j).

These are the quantities in the polynomial inequality `edge_energy`, at the edge from `i` to
`i + 1`, and from `j` to `j + 1`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- The magnitude `e_s(x + a, y + b) = V(x + a) p_s(x + a, y + b)` of an off-diagonal entry is
nondecreasing in the natural numbers `a` and `b`. -/
theorem firstEntry_mono (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ) {a b c d : ℕ}
    (ha : a ≤ c) (hb : b ≤ d) :
    (firstEntry s (rise x a) (rise y b) t : ℝ) ≤ firstEntry s (rise x c) (rise y d) t := by
  by_cases hx : ∀ i, 0 < rise x a i
  · have he : (adjacent s (rise x a) (rise y b) t : ℝ) ≤ adjacent s (rise x c) (rise y d) t := by
      apply le_trans (b := adjacent s (rise x c) (rise y b) t)
      · induction c, ha using Nat.le_induction with
        | base => exact le_rfl
        | succ k _ ih =>
          refine ih.trans ?_
          rw [← edgeValue_counts, ← edgeValue_counts, rise_succ, counts_add_one]
          exact (edge_left _ (counts_nonneg _) (counts_nonneg _) (Nat.cast_nonneg _)).le
      · induction d, hb using Nat.le_induction with
        | base => exact le_rfl
        | succ k _ ih =>
          refine ih.trans ?_
          rw [← edgeValue_counts, ← edgeValue_counts, rise_succ, counts_add_one]
          exact (edge_right _ (counts_nonneg _) (counts_nonneg _) (Nat.cast_nonneg _)).le
    have hm : (counts (rise x a) : Fin 3 → ℝ) ≤ counts (rise x c) := by
      intro i
      exact Nat.cast_le.mpr (Nat.add_le_add_left ha _)
    exact mul_le_mul he (volume_mono (counts_nonneg _) hm) (volume_nonneg _)
      ((adjacent_pos _ _ _ _ hx).le.trans he)
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    rw [firstEntry, volume_zero _ (Nat.eq_zero_of_le_zero hi), mul_zero]
    exact firstEntry_nonneg _ _ _ _

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The bound `L_i = e_s(y + n - i + 1, x + i)` for four times the entries of row `i` of the
shifted matrix to the left of the diagonal by two or three places. -/
def leftAllowance (i : Fin n) : ℝ :=
  firstEntry s (rise Q.y (n - i.val + 1)) (rise Q.x i.val) t

/-- The bound `R_i = e_s(y + n - i, x + i + 2)` for four times the entries of column `i` of the
shifted matrix below the diagonal by two or three places. -/
def rightAllowance (i : Fin n) : ℝ :=
  firstEntry s (rise Q.y (n - i.val)) (rise Q.x (i.val + 2)) t

/-- For `j = i + 2` or `j = i + 3`, `|M̃_s(j, i + 1)| ≤ R_i/4` and `|M̃_s(j, i + 1)| ≤ L_j/4`. -/
theorem backward_bands (i j : Fin n) (h : i.val + 2 = j.val ∨ i.val + 3 = j.val) :
    |Q.weighted s n t j.castSucc i.succ| ≤ Q.rightAllowance s n t i / 4 ∧
    |Q.weighted s n t j.castSucc i.succ| ≤ Q.leftAllowance s n t j / 4 := by
  have he := Q.back_bound s n t i.succ j.castSucc (by
    simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  rw [Fin.val_castSucc] at he
  constructor
  · exact he.trans (div_le_div_of_nonneg_right
      (firstEntry_mono s Q.y Q.x t (show n - (j.val - 1) ≤ n - i.val by omega)
        (show j.val - 1 ≤ i.val + 2 by omega)) (by norm_num))
  · exact he.trans (div_le_div_of_nonneg_right
      (firstEntry_mono s Q.y Q.x t (show n - (j.val - 1) ≤ n - j.val + 1 by omega)
        (show j.val - 1 ≤ j.val by omega)) (by norm_num))

end LoopChain

end LGT.SU3Vertex.LoopChart

end

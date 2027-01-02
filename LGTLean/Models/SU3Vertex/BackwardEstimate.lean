/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopRescaling

/-!
# The entries below the diagonal after the change of basis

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

Let `T = H_B/2` (`Q.stepScale n t`), `w_0 = 1`, `w_{i+1} = T w_i / V(x + i + 1)`, and let `M̃_s`
(`Q.weighted s n t`) have the entries `M_s(i, j) w_j / w_i`.

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.back_bound`: for `i < j ≤ i + 2`, the entry of `M̃_s` in row `j`
and column `i` satisfies `|M̃_s(j, i)| ≤ b_{j-1}/4`, where

    b_k = V(y + n - k) p_s(y + n - k, x + k)     (`Q.back s n t k`)

is the magnitude of the entry of `M_s` in row `k + 1` and column `k`. So both entries of row `j`
below the diagonal are bounded by the same number. The factor `1/4` is the bound for `w_i / w_j`
(`weight_ratio`), and the entry of `M_s` at distance two is compared with the neighbouring one
(`back_two`).
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- `w_i / w_j ≤ 1/4` for `j = i + 1` and `j = i + 2`. -/
theorem weight_ratio (i j : Fin (n + 1)) (h : i.val + 1 = j.val ∨ i.val + 2 = j.val) :
    Q.weights n t i / Q.weights n t j ≤ 1 / 4 := by
  rcases h with h | h
  · rw [Q.weight_step n t j i h, mul_div_cancel_left₀ _ (Q.weights_pos _ _ _).ne']
    exact Q.shrink_le _ _ (by omega)
  · let k : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hk : k.val + 1 = j.val := h
    rw [Q.weight_step n t k i rfl, Q.weight_step n t j k hk, mul_assoc,
      mul_div_cancel_left₀ _ (Q.weights_pos _ _ _).ne']
    exact (mul_le_of_le_one_right (Q.shrink_pos _ _ (show 0 < j.val by omega)).le
      ((Q.shrink_le n t (show k.val ≤ n by omega)).trans (by norm_num))).trans
        (Q.shrink_le _ _ (by omega))

/-- The magnitude `b_k = V(y + n - k) p_s(y + n - k, x + k)` of the entry of `M_s` in row `k + 1`
and column `k`. -/
def back (k : ℕ) : ℝ := firstEntry s (rise Q.y (n - k)) (rise Q.x k) t

/-- `b_k ≥ 0`. -/
theorem back_nonneg (k) : 0 ≤ Q.back s n t k := firstEntry_nonneg _ _ _ _

/-- For `j = i + 2`, the magnitude `V(y + n - i) V(y + n - i - 1)` of the entry of `M_s` in row `j`
and column `i` is at most `b_{j-1}`. -/
theorem back_two (i j : Fin (n + 1)) (h : i.val + 2 = j.val) :
    (secondSize (rise Q.y (n - i.val)) : ℝ) ≤ Q.back s n t (j.val - 1) := by
  have hp : 0 < n - i.val := by omega
  have hl : volume (counts (rise Q.y (n - i.val))) ≤
      (adjacent s (rise Q.y (n - (j.val - 1))) (rise Q.x (j.val - 1)) t : ℝ) := by
    have hm := Q.right_volume n t (show i.val ≤ n by omega)
    have hn := Q.backward_scale s n t (show j.val - 1 ≤ n by omega)
    linarith only [hm, hn, Q.stepScale_pos n t]
  rw [secondSize, rise_pred Q.y hp, show n - i.val - 1 = n - (j.val - 1) by omega, back,
    firstEntry]
  exact mul_le_mul_of_nonneg_right hl (volume_nonneg _)

/-- **Entries below the diagonal.** `|M̃_s(j, i)| ≤ b_{j-1}/4` for `j = i + 1` and `j = i + 2`. -/
theorem back_bound (i j : Fin (n + 1)) (h : i.val + 1 = j.val ∨ i.val + 2 = j.val) :
    |Q.weighted s n t j i| ≤ Q.back s n t (j.val - 1) / 4 := by
  have hm : |(Q.mat s n t j i : ℝ)| ≤ Q.back s n t (j.val - 1) := by
    rcases h with h | h
    · rw [Q.left_one _ _ _ _ _ h, abs_neg, abs_of_nonneg (firstEntry_nonneg _ _ _ _),
        show j.val - 1 = i.val by omega]
      exact le_rfl
    · rw [Q.left_two _ _ _ _ _ h, abs_neg, abs_of_nonneg (secondSize_nonneg _)]
      exact Q.back_two _ _ _ _ _ h
  rw [weighted, scaled_apply, mul_div_assoc, abs_mul,
    abs_of_pos (div_pos (Q.weights_pos _ _ _) (Q.weights_pos _ _ _)), div_eq_mul_one_div
      (Q.back _ _ _ _)]
  exact mul_le_mul hm (Q.weight_ratio _ _ i j h)
    (div_pos (Q.weights_pos _ _ _) (Q.weights_pos _ _ _)).le (Q.back_nonneg _ _ _ _)

end LGT.SU3Vertex.LoopChart.LoopChain

end

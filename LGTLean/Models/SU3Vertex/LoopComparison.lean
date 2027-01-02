/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.MixedEntries

/-!
# The entries of the two five-diagonal matrices of a chain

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

## Main results

* `diagonal`, `right_one`, `left_one`, `right_two`, `left_two` (in
  `LGT.SU3Vertex.LoopChart.LoopChain`): the entries of `M_s` on the five diagonals.
* `LGT.SU3Vertex.LoopChart.LoopChain.comparison`: let `i, j, k` be consecutive indices, increasing
  or decreasing, `0 ≤ a ≤ 7/2`, and `s'` the species other than `s`. Then
  `M_s(i, j) M_{s'}(j, k) + a M_s(i, i) M_{s'}(i, k) > 0`.
* `LGT.SU3Vertex.LoopChart.LoopChain.cross`: the case `a = 1`, in the form
  `ManyBody.InversePositive.Cross`. It is a hypothesis of the theorem on the second eigenvalue of
  the product `M_A M_B`.

Since `M_{s'}(i, k) < 0`, the inequality says that the path of two single steps exceeds the direct
step of length two.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The diagonal entry of `M_s` in row `i` is `d_s(x + i, y + n - i)`. -/
theorem diagonal (i : Fin (n + 1)) :
    Q.mat s n t i i = (center s (rise Q.x i.val) (rise Q.y (n - i.val)) t : ℝ) := by
  simp [mat, fiveBand]

/-- The entry of `M_s` in column `j` and row `j - 1` is `-V(X) p_s(X, Y)`, with `X = x + j` and
`Y = y + n - j`. -/
theorem right_one (i j : Fin (n + 1)) (h : i.val + 1 = j.val) :
    Q.mat s n t i j = -(firstEntry s (rise Q.x j.val) (rise Q.y (n - j.val)) t : ℝ) := by
  simp only [mat, Matrix.of_apply, fiveBand]
  rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  simp

/-- The entry of `M_s` in column `j` and row `j + 1` is `-V(Y) p_s(Y, X)`, with `X = x + j` and
`Y = y + n - j`. -/
theorem left_one (i j : Fin (n + 1)) (h : j.val + 1 = i.val) :
    Q.mat s n t i j = -(firstEntry s (rise Q.y (n - j.val)) (rise Q.x j.val) t : ℝ) := by
  simp only [mat, Matrix.of_apply, fiveBand]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left h, ite_eq_right (by omega)]
  simp

/-- The entry of `M_s` in column `j` and row `j - 2` is `-V(X) V(X - 1)`, with `X = x + j`. -/
theorem right_two (i j : Fin (n + 1)) (h : i.val + 2 = j.val) :
    Q.mat s n t i j = -(secondSize (rise Q.x j.val) : ℝ) := by
  simp only [mat, Matrix.of_apply, fiveBand]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

/-- The entry of `M_s` in column `j` and row `j + 2` is `-V(Y) V(Y - 1)`, with `Y = y + n - j`. -/
theorem left_two (i j : Fin (n + 1)) (h : j.val + 2 = i.val) :
    Q.mat s n t i j = -(secondSize (rise Q.y (n - j.val)) : ℝ) := by
  simp only [mat, Matrix.of_apply, fiveBand]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h]
  simp

/-- **Comparison of paths.** For consecutive indices `i, j, k` in either direction, `0 ≤ a ≤ 7/2`,
and the species `s'` other than `s`, `M_s(i, j) M_{s'}(j, k) + a M_s(i, i) M_{s'}(i, k) > 0`. -/
theorem comparison (i j k : Fin (n + 1)) (h : Run i j k) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 7 / 2) :
    0 < Q.mat s n t i j * Q.mat (!s) n t j k + a * Q.mat s n t i i * Q.mat (!s) n t i k := by
  rw [Q.diagonal]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [Q.right_one s n t _ _ h₁, Q.right_one _ n t _ _ h₂, Q.right_two _ _ _ _ _ (by omega),
      neg_mul_neg, mul_neg, ← sub_eq_add_neg, show n - i.val = n - j.val + 1 by omega,
      show n - j.val = n - k.val + 1 by omega]
    rw [show rise Q.x k.val = rise Q.x j.val + 1 from h₂ ▸ rise_succ _ _,
      show rise Q.x j.val = rise Q.x i.val + 1 from h₁ ▸ rise_succ _ _, rise_succ, rise_succ]
    exact mixed_entries s false _ _ _ ha ha'
  · rw [Q.left_one s n t _ _ h₂, Q.left_one _ n t _ _ h₁, Q.left_two _ _ _ _ _ (by omega),
      neg_mul_neg, mul_neg, ← sub_eq_add_neg, show n - k.val = n - j.val + 1 by omega,
      show n - j.val = n - i.val + 1 by omega]
    rw [show rise Q.x i.val = rise Q.x j.val + 1 from h₂ ▸ rise_succ _ _,
      show rise Q.x j.val = rise Q.x k.val + 1 from h₁ ▸ rise_succ _ _, rise_succ, rise_succ]
    exact mixed_entries s true _ _ _ ha ha'

/-- The comparison of paths with `a = 1`, for the two matrices in either order. -/
theorem cross : Cross (Q.mat s n t) (Q.mat (!s) n t) := by
  intro i j k hr
  simpa only [one_mul] using Q.comparison s n t i j k hr zero_le_one (by norm_num)

end LGT.SU3Vertex.LoopChart.LoopChain

end

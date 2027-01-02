/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ScaleEstimates
import LGTLean.Models.SU3Vertex.LoopComparison
import LGTLean.Net.InversePositive.Rescaling

/-!
# A diagonal change of basis with constant outer diagonal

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

Let `T = H_B/2` (`Q.stepScale n t`).

## Main definitions

Put `w_0 = 1` and `w_{i+1} = T w_i / V(x + i + 1)` (`Q.weights n t`), and let `M̃_s` be the matrix
with the entries `M_s(i, j) w_j / w_i` (`Q.weighted s n t`), similar to `M_s`. Both species use the
same numbers `w_i`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.weighted_diag`: the diagonal of `M̃_s` is that of `M_s`.
* `LGT.SU3Vertex.LoopChart.LoopChain.weighted_first`: `M̃_s(j - 1, j) = -T p_s(X, Y)` with the
  triples `X = x + j`, `Y = y + n - j`.
* `LGT.SU3Vertex.LoopChart.LoopChain.weighted_second`: `M̃_s(j - 2, j) = -T²` for `2 ≤ j ≤ n`.
* `LGT.SU3Vertex.LoopChart.LoopChain.shrink_le`: `w_{i-1} / w_i = V(x + i)/T ≤ 1/4` for `1 ≤ i ≤ n`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The quotient `V(x + i)/T`, which equals `w_{i-1}/w_i` for `i ≥ 1`. -/
def shrink (i : ℕ) := volume (counts (rise Q.x i)) / Q.stepScale n t

/-- `V(x + i)/T > 0` for `i ≥ 1`. -/
theorem shrink_pos {i : ℕ} (hi : 0 < i) : 0 < Q.shrink n t i :=
  div_pos (volume_pos _ (rise_pos _ hi)) (Q.stepScale_pos _ _)

/-- `V(x + i)/T ≤ 1/4` for `i ≤ n`. -/
theorem shrink_le {i : ℕ} (hi : i ≤ n) : Q.shrink n t i ≤ 1 / 4 := by
  apply (div_le_iff₀ (Q.stepScale_pos _ _)).mpr
  linarith only [Q.left_volume n t hi]

/-- The numbers `w_0 = 1`, `w_{i+1} = T w_i / V(x + i + 1)`. -/
def weightAt : ℕ → ℝ
  | 0 => 1
  | i + 1 => weightAt i / Q.shrink n t (i + 1)

/-- The numbers `w_i` are positive. -/
theorem weightAt_pos (i : ℕ) : 0 < Q.weightAt n t i := by
  induction i with
  | zero => exact one_pos
  | succ i ih => exact div_pos ih (Q.shrink_pos _ _ (Nat.succ_pos _))

/-- The numbers `w_0, …, w_n` as a vector. -/
def weights (i : Fin (n + 1)) := Q.weightAt n t i.val

theorem weights_pos (i) : 0 < Q.weights n t i := Q.weightAt_pos _ _ _

/-- `w_{i-1} = w_i V(x + i)/T`. -/
theorem weight_step (i j : Fin (n + 1)) (h : j.val + 1 = i.val) :
    Q.weights n t j = Q.weights n t i * Q.shrink n t i.val := by
  rw [weights, weights, ← h, weightAt, div_mul_cancel₀ _ (Q.shrink_pos _ _ (Nat.succ_pos _)).ne']

/-- The matrix `M̃_s` with the entries `M_s(i, j) w_j / w_i`. -/
def weighted := scaled (Q.mat s n t) (Q.weights n t)

/-- The diagonal entries of `M̃_s` are those of `M_s`: `d_s(x + i, y + n - i)`. -/
theorem weighted_diag (i : Fin (n + 1)) :
    Q.weighted s n t i i = center s (rise Q.x i.val) (rise Q.y (n - i.val)) t := by
  rw [weighted, scaled_apply, Q.diagonal, mul_div_cancel_right₀ _ (Q.weights_pos _ _ i).ne']

/-- `-M̃_s(j - 1, j) = T p_s(x + j, y + n - j)`. -/
theorem weighted_first (i j : Fin (n + 1)) (h : i.val + 1 = j.val) :
    -Q.weighted s n t i j =
      Q.stepScale n t * adjacent s (rise Q.x j.val) (rise Q.y (n - j.val)) t := by
  have hp := Q.stepScale_pos n t
  have hq := Q.weights_pos n t j
  have hv := volume_pos (rise Q.x j.val) (rise_pos _ (by omega))
  rw [weighted, scaled_apply, Q.right_one s n t i j h, firstEntry, Q.weight_step _ _ _ _ h,
    shrink]
  field_simp

/-- The entries of `M̃_s` at distance two above the diagonal are all equal to `-T²`. -/
theorem weighted_second (i j : Fin n) (h : i.val + 1 = j.val) :
    Q.weighted s n t i.castSucc j.succ = -(Q.stepScale n t ^ 2) := by
  have hp := Q.stepScale_pos n t
  have hq := Q.weights_pos n t j.succ
  have hv := volume_pos (rise Q.x j.succ.val) (rise_pos _ (Nat.succ_pos _))
  rw [Fin.val_succ] at hv
  have hw := volume_pos (rise Q.x j.val) (rise_pos _ (by omega))
  rw [weighted, scaled_apply, Q.right_two s n t i.castSucc j.succ (by simp [h]),
    Q.weight_step _ _ j.castSucc i.castSucc h, Q.weight_step _ _ j.succ j.castSucc rfl,
    secondSize, rise_pred Q.x (j := j.succ.val) (Nat.succ_pos _), shrink, shrink,
    Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
  field_simp

end LGT.SU3Vertex.LoopChart.LoopChain

end

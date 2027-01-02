/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopRescaling

/-!
# Backward coefficients in the weighted recurrence

Every backward jump terminating at a given row is controlled by the
unweighted nearest coefficient terminating at that same row.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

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

def back (k : ℕ) : ℝ := firstEntry s (rise Q.y (n - k)) (rise Q.x k) t

theorem back_nonneg (k) : 0 ≤ Q.back s n t k := firstEntry_nonneg _ _ _ _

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

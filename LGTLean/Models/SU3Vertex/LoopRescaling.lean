/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ScaleEstimates
import LGTLean.Models.SU3Vertex.LoopComparison
import LGTLean.Net.InversePositive.Rescaling

/-!
# A basis with constant outer diagonal

Divide successive coordinates by a ratio of loop volume to half the
common scale. Then the entire forward diagonal at distance two is
constant. In the shifted symmetric part it cancels a central term.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- Change of basis at the edge ending at index `i`. -/
def shrink (i : ℕ) := volume (counts (rise Q.x i)) / Q.stepScale n t

theorem shrink_pos {i : ℕ} (hi : 0 < i) : 0 < Q.shrink n t i :=
  div_pos (volume_pos _ (rise_pos _ hi)) (Q.stepScale_pos _ _)

theorem shrink_le {i : ℕ} (hi : i ≤ n) : Q.shrink n t i ≤ 1 / 4 := by
  apply (div_le_iff₀ (Q.stepScale_pos _ _)).mpr
  linarith only [Q.left_volume n t hi]

def weightAt : ℕ → ℝ
  | 0 => 1
  | i + 1 => weightAt i / Q.shrink n t (i + 1)

theorem weightAt_pos (i : ℕ) : 0 < Q.weightAt n t i := by
  induction i with
  | zero => exact one_pos
  | succ i ih => exact div_pos ih (Q.shrink_pos _ _ (Nat.succ_pos _))

def weights (i : Fin (n + 1)) := Q.weightAt n t i.val

theorem weights_pos (i) : 0 < Q.weights n t i := Q.weightAt_pos _ _ _

theorem weight_step (i j : Fin (n + 1)) (h : j.val + 1 = i.val) :
    Q.weights n t j = Q.weights n t i * Q.shrink n t i.val := by
  rw [weights, weights, ← h, weightAt, div_mul_cancel₀ _ (Q.shrink_pos _ _ (Nat.succ_pos _)).ne']

def weighted := scaled (Q.mat s n t) (Q.weights n t)

theorem weighted_diag (i : Fin (n + 1)) :
    Q.weighted s n t i i = center s (rise Q.x i.val) (rise Q.y (n - i.val)) t := by
  rw [weighted, scaled_apply, Q.diagonal, mul_div_cancel_right₀ _ (Q.weights_pos _ _ i).ne']

theorem weighted_first (i j : Fin (n + 1)) (h : i.val + 1 = j.val) :
    -Q.weighted s n t i j =
      Q.stepScale n t * adjacent s (rise Q.x j.val) (rise Q.y (n - j.val)) t := by
  have hp := Q.stepScale_pos n t
  have hq := Q.weights_pos n t j
  have hv := volume_pos (rise Q.x j.val) (rise_pos _ (by omega))
  rw [weighted, scaled_apply, Q.right_one s n t i j h, firstEntry, Q.weight_step _ _ _ _ h,
    shrink]
  field_simp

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

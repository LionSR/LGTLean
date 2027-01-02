/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingMargins
import LGTLean.Models.SU3Vertex.WeightedEnergy
import LGTLean.Net.InversePositive.OneSample
import LGTLean.Net.InversePositive.ColumnLoss

/-!
# The two five-diagonal factors satisfy the shooting hypotheses

Strict column dominance and the common outer diagonal are
independent of the order of the residual counts.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

def leftCounts (i : Fin (n + 1)) : Fin 3 → ℝ := counts (rise Q.x i.val)
def rightCounts (i : Fin (n + 1)) : Fin 3 → ℝ := counts (rise Q.y (n - i.val))

def volumeAt (i : Fin (n + 1)) := volume (Q.leftCounts n i)

def rateAt (i : Fin (n + 1)) := edgeValue s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ)

def columnAt (i : Fin (n + 1)) := colMass s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ)

theorem left_step {i j : Fin (n + 1)} (h : i.val + 1 = j.val) :
    Q.leftCounts n j = Q.leftCounts n i + 1 := by
  rw [leftCounts, leftCounts, ← h, rise_succ, counts_add_one]

theorem right_step {i j : Fin (n + 1)} (h : i.val + 1 = j.val) :
    Q.rightCounts n i = Q.rightCounts n j + 1 := by
  rw [rightCounts, rightCounts, show n - i.val = n - j.val + 1 by omega,
    rise_succ, counts_add_one]

theorem scale_at (i : Fin (n + 1)) :
    Q.stepScale n t = unitScale (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) / 2 :=
  Q.stepScale_eq n t (show i.val ≤ n by omega)

theorem site_at (i : Fin (n + 1)) :
    Q.mat s n t i i = siteValue s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [diagonal, leftCounts, rightCounts, siteValue_counts]

theorem first_band (pf : PerronFor (Fin (n + 1))) :
    RightBand (Q.mat s n t) (Q.volumeAt n) (Q.rateAt s n t) := by
  constructor
  · apply (Q.fiveZ s n t).columnZ
    intro j
    apply (Q.abs_col s n t pf j).trans_lt
    rw [Q.site_at]
    exact Shooting.loss_pos s (counts_nonneg _) (counts_nonneg _) (Nat.cast_nonneg t)
  · obtain ⟨i, hi⟩ := Q.hx
    rw [volumeAt, leftCounts, Fin.val_zero, rise_zero]
    exact volume_zero _ hi
  · intro j hj
    exact volume_pos _ (rise_pos _ (show 0 < j.val from hj))
  · intro j hj
    rw [rateAt, leftCounts, rightCounts, edgeValue_counts]
    exact adjacent_pos _ _ _ _ (rise_pos _ (show 0 < j.val from hj))
  · intro i j h
    rw [Q.right_one _ _ _ _ _ h, firstEntry, rateAt, volumeAt, leftCounts, rightCounts,
      edgeValue_counts, mul_comm]
  · intro i j l h h'
    rw [Q.right_two s n t i l (by omega), secondSize, rise_pred _ (by omega),
      show l.val - 1 = j.val by omega]
    rfl

theorem shooting_pair (pf : PerronFor (Fin (n + 1))) :
    ShootingPair (Q.mat false n t) (Q.mat true n t) (Q.weights n t) (Q.volumeAt n)
      (Q.rateAt false n t) (Q.rateAt true n t) (Q.stepScale n t) := by
  refine ⟨Q.stepScale_pos n t, Q.weights_pos n t, ?_, ?_, Q.first_band _ n t pf,
    Q.first_band _ n t pf, Q.energy _ _ _, Q.energy _ _ _⟩
  · intro i j h
    rw [Q.weight_step _ _ j i h, shrink, volumeAt, leftCounts]
    have hp := Q.stepScale_pos n t
    field_simp
  · intro i
    rw [volumeAt, leftCounts]
    linarith only [Q.left_volume n t (show i.val ≤ n by omega), Q.stepScale_pos n t]

end LGT.SU3Vertex.LoopChart.LoopChain

end

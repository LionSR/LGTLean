/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.MixedEntries

/-!
# Two-step comparison on both loop blocks

The inequality is invariant under reflecting the chain and exchanging
the two species. It holds with either block acting first.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem diagonal (i : Fin (n + 1)) :
    Q.mat s n t i i = (center s (rise Q.x i.val) (rise Q.y (n - i.val)) t : ℝ) := by
  simp [mat, fiveBand]

theorem right_one (i j : Fin (n + 1)) (h : i.val + 1 = j.val) :
    Q.mat s n t i j = -(firstEntry s (rise Q.x j.val) (rise Q.y (n - j.val)) t : ℝ) := by
  simp only [mat, Matrix.of_apply, fiveBand]
  rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  simp

theorem left_one (i j : Fin (n + 1)) (h : j.val + 1 = i.val) :
    Q.mat s n t i j = -(firstEntry s (rise Q.y (n - j.val)) (rise Q.x j.val) t : ℝ) := by
  simp only [mat, Matrix.of_apply, fiveBand]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left h, ite_eq_right (by omega)]
  simp

theorem right_two (i j : Fin (n + 1)) (h : i.val + 2 = j.val) :
    Q.mat s n t i j = -(secondSize (rise Q.x j.val) : ℝ) := by
  simp only [mat, Matrix.of_apply, fiveBand]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem left_two (i j : Fin (n + 1)) (h : j.val + 2 = i.val) :
    Q.mat s n t i j = -(secondSize (rise Q.y (n - j.val)) : ℝ) := by
  simp only [mat, Matrix.of_apply, fiveBand]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h]
  simp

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

theorem cross : Cross (Q.mat s n t) (Q.mat (!s) n t) := by
  intro i j k hr
  simpa only [one_mul] using Q.comparison s n t i j k hr zero_le_one (by norm_num)

end LGT.SU3Vertex.LoopChart.LoopChain

end

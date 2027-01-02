/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BackwardEstimate

/-!
# Costs of the two incoming bands on each side

Enlarge the link counts independently. This avoids subtracting site
indices from the polynomial certificate at either boundary.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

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

def leftAllowance (i : Fin n) : ℝ :=
  firstEntry s (rise Q.y (n - i.val + 1)) (rise Q.x i.val) t

def rightAllowance (i : Fin n) : ℝ :=
  firstEntry s (rise Q.y (n - i.val)) (rise Q.x (i.val + 2)) t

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

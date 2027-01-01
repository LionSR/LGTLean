/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.DifferenceSigns

/-!
# How the first three diagonals transform under differencing

At a boundary there is no ghost entry. The same inequalities follow
from the half-chain sums, including the last available edge.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}

theorem derivative_adjacent (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin n) (h : i.val + 1 = j.val) :
    derivative A i i - derivative A i j = A i.succ i.succ - A i.castSucc i.succ ∧
    derivative A j j - derivative A j i =
      A j.castSucc j.castSucc - A j.succ j.castSucc := by
  have he : step i - step j = Pi.single i.succ (1 : ℝ) := by
    funext k
    rw [Pi.sub_apply, Pi.single_apply]
    simp only [step, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> first | omega | ring
  have he' : i.succ = j.castSucc := Fin.ext h
  simp only [derivative, Matrix.of_apply]
  constructor
  · rw [← Pi.sub_apply, ← map_sub, ← mulVec_sub, he, mulVec_single_one, delta_apply]
    rfl
  · rw [← neg_sub, ← Pi.sub_apply, ← map_sub, ← mulVec_sub, he, he', mulVec_single_one,
      delta_apply, neg_sub]
    rfl

theorem FiveZ.right_bound (h : FiveZ A) (i j : Fin n) (hij : i < j) :
    derivative A i j ≤ A i.succ j.succ - A i.castSucc j.succ := by
  rw [derivative_right, ← add_sum_erase _ _ (mem_univ j.succ), ite_eq_left (by simp)]
  apply add_le_of_nonpos_right
  refine sum_nonpos fun k hk ↦ ?_
  have hn : k.val ≠ j.val + 1 := fun e ↦ (mem_erase.mp hk).1 (Fin.ext e)
  split
  · rw [h.far i.castSucc k (by simp; omega), sub_zero]
    exact h.off _ _ (fun e ↦ by have := congrArg Fin.val e; simp at this; omega)
  · exact le_rfl

theorem FiveZ.left_bound (h : FiveZ A) (h₁ : A *ᵥ 1 = 1) (i j : Fin n) (hij : j < i) :
    derivative A i j ≤ A i.castSucc j.castSucc - A i.succ j.castSucc := by
  rw [derivative_left h₁, ← add_sum_erase _ _ (mem_univ j.castSucc), ite_eq_left (by simp)]
  apply add_le_of_nonpos_right
  refine sum_nonpos fun k hk ↦ ?_
  have hn : k.val ≠ j.val := fun e ↦ (mem_erase.mp hk).1 (Fin.ext e)
  split
  · rw [h.far i.succ k (by simp; omega), sub_zero]
    exact h.off _ _ (fun e ↦ by have := congrArg Fin.val e; simp at this; omega)
  · exact le_rfl

theorem FiveZ.right_outer (h : FiveZ A) (i j : Fin n) (hij : i.val + 2 = j.val) :
    derivative A i j = A i.succ j.succ := by
  rw [derivative_right, sum_eq_single j.succ]
  · rw [ite_eq_left (by simp), h.far i.castSucc _ (by simp; omega), sub_zero]
  · intro k _ hk
    have hn : k.val ≠ j.val + 1 := fun e ↦ hk (Fin.ext e)
    split
    · rw [h.far i.succ _ (by simp; omega), h.far i.castSucc _ (by simp; omega), sub_zero]
    · rfl
  · simp

theorem FiveZ.left_outer (h : FiveZ A) (h₁ : A *ᵥ 1 = 1) (i j : Fin n) (hij : j.val + 2 = i.val) :
    derivative A i j = A i.castSucc j.castSucc := by
  rw [derivative_left h₁, sum_eq_single j.castSucc]
  · rw [ite_eq_left (by simp), h.far i.succ _ (by simp; omega), sub_zero]
  · intro k _ hk
    have hn : k.val ≠ j.val := fun e ↦ hk (Fin.ext e)
    split
    · rw [h.far i.castSucc _ (by simp; omega), h.far i.succ _ (by simp; omega), sub_zero]
    · rfl
  · simp

end ManyBody.InversePositive

end

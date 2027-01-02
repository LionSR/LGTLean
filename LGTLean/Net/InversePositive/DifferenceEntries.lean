/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.DifferenceSigns

/-!
# Entries near the diagonal of the action on differences

Let `A` be a matrix on `n + 1` sites and `derivative A` the `n × n` matrix of its action on the
differences `x (i+1) - x i`. The file computes or bounds the entries of `derivative A` at distance
at most two from the diagonal by entries of `A`. The formulas for differences of two neighbouring
entries hold for every `A`. For a five-diagonal Z-matrix (`FiveZ`), with row sums one where entries
below the diagonal are concerned, an entry at distance two is an entry of `A` at distance two, and
the off-diagonal entries are bounded by differences of two entries of `A` in the same column. The
rows at the ends need no separate treatment.

## Main results

* `ManyBody.InversePositive.derivative_adjacent`.
* `ManyBody.InversePositive.FiveZ.right_bound`, `ManyBody.InversePositive.FiveZ.left_bound`.
* `ManyBody.InversePositive.FiveZ.right_outer`, `ManyBody.InversePositive.FiveZ.left_outer`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}

/-- The difference of a diagonal entry of `derivative A` and its neighbour in the same row is a
difference of two entries of `A` in one column. Here `j = i + 1`. -/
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

/-- For `i < j`, the entry `(i, j)` of `derivative A` is at most `A (i+1) (j+1) - A i (j+1)`. -/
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

/-- If the row sums are one and `j < i`, the entry `(i, j)` of `derivative A` is at most
`A i j - A (i+1) j`. -/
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

/-- Above the diagonal, the entry `(i, i+2)` of `derivative A` is `A (i+1) (i+3)`. -/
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

/-- If the row sums are one, the entry `(j+2, j)` of `derivative A` is `A (j+2) j`. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Difference

/-!
# The sign pattern of the action on differences

Let `A` and `B` be five-diagonal Z-matrices on `n + 1` sites (`FiveZ`: nonpositive off-diagonal
entries, negative ones at distance one from the diagonal, zero ones at distance more than two) with
row sums one, and suppose that

  `0 < A i j * B j k + A i i * B i k`   (`Cross A B`)

for three consecutive indices in either order. Then the matrix `derivative B`, the action of `B` on
the differences `x (i+1) - x i`, is again a five-diagonal Z-matrix (`Cross.derivative`).

The entry `(i, j)` of `derivative B` is the sum of `B (i+1) k - B i k` over `k > j`, or, since the
row sums are equal, of `B i k - B (i+1) k` over `k ≤ j`. Away from the diagonal all terms of one of
these sums have the right sign, except possibly the one at the site nearest to the row, where the
two entries are at distance one and two from the diagonal. There the condition `Cross A B` and
`A i i + A i j ≥ 1` give `B j k < B i k`.

## Main results

* `ManyBody.InversePositive.derivative_right`, `ManyBody.InversePositive.derivative_left`: the two
  formulas for the entries.
* `ManyBody.InversePositive.Cross.derivative`: the sign pattern.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- If the row sums are one, `A i i + A i j ≥ 1` for `i ≠ j`. -/
theorem FiveZ.diag_add (h : FiveZ A) (h₁ : A *ᵥ 1 = 1) (i j : Fin n) (hne : i ≠ j) :
    1 ≤ A i i + A i j := by
  have hr := congrFun h₁ i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at hr
  rw [← hr, ← sum_pair (f := A i) hne]
  exact sum_le_sum_of_subset_of_nonpos (subset_univ _) (fun k _ hk ↦ h.off i k
    (fun e ↦ hk (by simp [e])))

/-- For consecutive indices `i, j, k`, the entry of `B` at distance one from the diagonal is
smaller than that at distance two in the same column: `B j k < B i k`. -/
theorem Cross.strict (h : Cross A B) (hA : FiveZ A) (hB : FiveZ B) (h₁ : A *ᵥ 1 = 1)
    (i j k : Fin n) (hr : Run i j k) : B j k < B i k := by
  have hp := h i j k hr
  unfold Run at hr
  have he := hA.edge i j (by omega)
  have hn := hB.off i k (by omega)
  have hd := hA.diag_add h₁ i j (by omega)
  by_contra! h'
  have hb := mul_le_mul_of_nonpos_left h' he.le
  have hx := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hd) hn
  linarith

/-- If `j` is next to `i` and `k` lies beyond `j`, then `B j k ≤ B i k`. -/
theorem Cross.weak (h : Cross A B) (hA : FiveZ A) (hB : FiveZ B) (h₁ : A *ᵥ 1 = 1)
    (i j k : Fin n)
    (hr : i.val + 1 = j.val ∧ j.val < k.val ∨ j.val + 1 = i.val ∧ k.val < j.val) :
    B j k ≤ B i k := by
  by_cases he : Run i j k
  · exact (h.strict hA hB h₁ i j k he).le
  unfold Run at he
  rw [hB.far i k (by omega)]
  exact hB.off j k (by omega)

section Quotient

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}

/-- The entries of `derivative B` as sums over the sites to the right. -/
theorem derivative_right (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin n) :
    derivative B i j =
      ∑ k : Fin (n + 1), if j.val < k.val then B i.succ k - B i.castSucc k else 0 := by
  simp only [derivative, Matrix.of_apply, delta_apply, mulVec, dotProduct, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  unfold step
  split <;> simp

/-- If the row sums of `B` are one, the entries of `derivative B` as sums over the sites to the
left. -/
theorem derivative_left (h₂ : B *ᵥ 1 = 1) (i j : Fin n) :
    derivative B i j =
      ∑ k : Fin (n + 1), if k.val ≤ j.val then B i.castSucc k - B i.succ k else 0 := by
  have he : derivative B i j = (B *ᵥ (1 - step j)) i.castSucc - (B *ᵥ (1 - step j)) i.succ := by
    rw [mulVec_sub, h₂, derivative, Matrix.of_apply, delta_apply, Pi.sub_apply, Pi.sub_apply,
      Pi.one_apply, Pi.one_apply]
    ring
  rw [he]
  simp only [mulVec, dotProduct, ← sum_sub_distrib, Pi.sub_apply, Pi.one_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  unfold step
  split_ifs <;> first | omega | ring

/-- If `A` and `B` are five-diagonal Z-matrices with row sums one and `Cross A B` holds, then
`derivative B` is a five-diagonal Z-matrix. -/
theorem Cross.derivative (h : Cross A B) (hA : FiveZ A) (hB : FiveZ B)
    (h₁ : A *ᵥ 1 = 1) (h₂ : B *ᵥ 1 = 1) : FiveZ (InversePositive.derivative B) := by
  have right (i j : Fin n) (hij : i < j) (k : Fin (n + 1)) (_ : k ∈ univ) :
      (if j.val < k.val then B i.succ k - B i.castSucc k else 0) ≤ 0 := by
    split
    · exact sub_nonpos.mpr (h.weak hA hB h₁ _ _ _ (Or.inl ⟨rfl, by simp; omega⟩))
    · exact le_rfl
  have left (i j : Fin n) (hij : j < i) (k : Fin (n + 1)) (_ : k ∈ univ) :
      (if k.val ≤ j.val then B i.castSucc k - B i.succ k else 0) ≤ 0 := by
    split
    · exact sub_nonpos.mpr (h.weak hA hB h₁ _ _ _ (Or.inr ⟨rfl, by simp; omega⟩))
    · exact le_rfl
  constructor
  · intro i j he
    rcases lt_or_gt_of_ne he with hij | hij
    · rw [derivative_right]
      exact sum_nonpos (right i j hij)
    · rw [derivative_left h₂]
      exact sum_nonpos (left i j hij)
  · intro i j he
    rcases he with hij | hij
    · rw [derivative_right]
      refine sum_neg' (right i j (by omega)) ⟨j.succ, mem_univ _, ?_⟩
      rw [ite_eq_left (by simp)]
      exact sub_neg.mpr (h.strict hA hB h₁ _ _ _ (Or.inl ⟨rfl, by simp [hij]⟩))
    · rw [derivative_left h₂]
      refine sum_neg' (left i j (by omega)) ⟨j.castSucc, mem_univ _, ?_⟩
      rw [ite_eq_left (by simp)]
      exact sub_neg.mpr (h.strict hA hB h₁ _ _ _ (Or.inr ⟨hij, rfl⟩))
  · intro i j he
    rcases he with hij | hij
    · rw [derivative_right]
      refine sum_eq_zero fun k _ ↦ ?_
      split
      · rw [hB.far _ _ (by simp only [Fin.val_succ]; omega),
          hB.far _ _ (by simp only [Fin.val_castSucc]; omega), sub_zero]
      · rfl
    · rw [derivative_left h₂]
      refine sum_eq_zero fun k _ ↦ ?_
      split
      · rw [hB.far _ _ (by simp only [Fin.val_castSucc]; omega),
          hB.far _ _ (by simp only [Fin.val_succ]; omega), sub_zero]
      · rfl

end Quotient

end ManyBody.InversePositive

end

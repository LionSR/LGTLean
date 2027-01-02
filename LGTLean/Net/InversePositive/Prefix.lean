/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.PositiveSection

/-!
# Sums of the first equations of a five-diagonal system

Let `A` be a five-diagonal Z-matrix with positive column sums (`ColumnZ A`). For a column `i` let

  `backwardMass A i = -∑ j < i, A j i ≥ 0`

be the absolute value of the sum of the entries above the diagonal. Summing the rows `0, …, i` of
`A x` for `x ≥ 0`, the columns before `i` contribute nonnegative terms, and of the columns after `i`
only `j = i + 1` and `l = i + 2` enter. This gives a lower bound that does not depend on the values
of `x` before `i`:

  `(A i i - backwardMass A i) x i - backwardMass A j * x j + A i l * x l ≤ ∑ p ≤ i, (A x) p`.

If `x` solves `A x + σ y = 0` at the sites before `k` (`Section A k σ a x y`) and `i < k`, the
right-hand side is `-σ ∑ p ≤ i, y p`.

## Main definitions

* `ManyBody.InversePositive.backwardMass`.

## Main results

* `ManyBody.InversePositive.ColumnZ.prefix`, `ManyBody.InversePositive.Section.prefix`: the sum of
  the first rows.
* `ManyBody.InversePositive.Section.jump`: the estimate from one row.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {a : ℝ} {i j l : Fin (n + 1)}

/-- The absolute value of the sum of the entries of column `i` above the diagonal, for a matrix
with nonpositive off-diagonal entries. -/
def backwardMass (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :=
  -(∑ j ∈ Iio i, A j i)

/-- The diagonal entry minus `backwardMass` is the sum of the entries of the column down to the
diagonal. -/
theorem diagonal_sub_mass (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : A i i - backwardMass A i = ∑ j ∈ Iic i, A j i := by
  have h : Iic i = insert i (Iio i) := by
    ext j
    simp only [mem_Iic, mem_insert, mem_Iio]
    omega
  rw [backwardMass, sub_neg_eq_add, h, sum_insert (by simp)]

/-- For a five-diagonal Z-matrix with positive column sums, the sum of the entries of a column down
to the diagonal is positive. -/
theorem ColumnZ.remainder (h : ColumnZ A) (i : Fin (n + 1)) :
    0 < A i i - backwardMass A i := by
  rw [diagonal_sub_mass]
  exact h.partial (by simp)

private theorem end_column (ha : FiveZ A) (hl : i.val + 2 = l.val) :
    ∑ p ∈ Iic i, A p l = A i l := by
  apply sum_eq_single_of_mem i (by simp)
  intro p hp hn
  exact ha.far _ _ (Or.inl (by have := mem_Iic.mp hp; omega))

/-- A lower bound for the sum of `A x` over the rows `0, …, i`, for `x ≥ 0`, in terms of `x` at
`i`, `j = i + 1` and `l = i + 2`. -/
theorem ColumnZ.prefix (ha : ColumnZ A) {i j l : Fin (n + 1)}
    (h₁ : i.val + 1 = j.val) (h₂ : j.val + 1 = l.val) (hx : 0 ≤ x) :
    (A i i - backwardMass A i) * x i - backwardMass A j * x j + A i l * x l ≤
      ∑ p ∈ Iic i, (A *ᵥ x) p := by
  let f (q : Fin (n + 1)) := (∑ p ∈ Iic i, A p q) * x q
  have he : Iio j = Iic i := by ext; simp only [mem_Iio, mem_Iic]; omega
  have hf : f j = -backwardMass A j * x j := by simp [f, backwardMass, he]
  have hg : f l = A i l * x l := by
    dsimp [f]
    rw [end_column ha.toFiveZ (by omega)]
  have hp : ∀ q ∉ ({i, j, l} : Finset _), 0 ≤ f q := by
    intro q hq
    simp only [mem_insert, mem_singleton, not_or] at hq
    refine mul_nonneg ?_ (hx q)
    rcases le_or_gt q i with h | h
    · exact (ha.partial (mem_Iic.mpr h)).le
    · apply sum_nonneg
      intro p h'
      rw [ha.far p q (Or.inl (by have := mem_Iic.mp h'; omega))]
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j, l} : Finset _))
    (f := f) (fun q _ hq ↦ hp q hq)
  rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega), sum_insert (by simp; omega),
    sum_singleton, hf, hg] at hs
  simp only [mulVec, dotProduct]
  rw [sum_comm]
  simp_rw [← sum_mul]
  change _ ≤ ∑ q, f q
  rw [diagonal_sub_mass]
  change f i - _ + _ ≤ _
  linarith only [hs]

/-- If `x ≥ 0` solves `A x + σ y = 0` at the sites before `k`, the sum of the equations up to
`i < k` bounds `x i` and the sum of `y` by the values of `x` at `j = i + 1` and `l = i + 2`. -/
theorem Section.prefix {i j l : Fin (n + 1)} (h : Section A k σ a x y) (ha : ColumnZ A)
    (h₁ : i.val + 1 = j.val) (h₂ : j.val + 1 = l.val) (hi : i < k) (hx : 0 ≤ x) :
    (A i i - backwardMass A i) * x i + σ * (∑ p ∈ Iic i, y p) ≤
      backwardMass A j * x j - A i l * x l := by
  have hm : ∑ p ∈ Iic i, ((A *ᵥ x) p + σ * y p) = 0 :=
    sum_eq_zero fun p hp ↦ h.equation _ ((mem_Iic.mp hp).trans_lt hi)
  rw [sum_add_distrib, ← mul_sum] at hm
  linarith only [hm, ha.prefix h₁ h₂ hx]

/-- If `x ≥ 0` solves `A x + σ y = 0` at the sites before `k`, then
`-A i j * x j ≤ A i i * x i + σ y i` for `i < k` and `j ≠ i`. -/
theorem Section.jump (h : Section A k σ a x y) (ha : FiveZ A)
    (hi : i < k) (hij : i ≠ j) (hx : 0 ≤ x) :
    -A i j * x j ≤ A i i * x i + σ * y i := by
  have hm : ∑ p ∈ ({i, j} : Finset _), A i p * x p ≥ ∑ p, A i p * x p := by
    apply sum_le_sum_of_subset_of_nonpos (subset_univ _)
    intro p _ hp
    simp only [mem_insert, mem_singleton, not_or] at hp
    exact mul_nonpos_of_nonpos_of_nonneg (ha.off i p (Ne.symm hp.1)) (hx p)
  rw [sum_insert (by simpa using hij), sum_singleton] at hm
  have he := h.equation i hi
  simp only [mulVec, dotProduct] at he
  linarith only [he, hm]

end ManyBody.InversePositive

end

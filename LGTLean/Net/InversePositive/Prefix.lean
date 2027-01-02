/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.PositiveSection

/-!
# Summing the equations through a site

A strictly positive column excess turns all earlier columns into
nonnegative terms. The bound depends only on the next two columns,
even for a long prefix.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {a : ℝ} {i j l : Fin (n + 1)}

/-- Total jump from column `i` towards smaller indices. -/
def backwardMass (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :=
  -(∑ j ∈ Iio i, A j i)

theorem diagonal_sub_mass (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : A i i - backwardMass A i = ∑ j ∈ Iic i, A j i := by
  have h : Iic i = insert i (Iio i) := by
    ext j
    simp only [mem_Iic, mem_insert, mem_Iio]
    omega
  rw [backwardMass, sub_neg_eq_add, h, sum_insert (by simp)]

theorem ColumnZ.remainder (h : ColumnZ A) (i : Fin (n + 1)) :
    0 < A i i - backwardMass A i := by
  rw [diagonal_sub_mass]
  exact h.partial (by simp)

private theorem end_column (ha : FiveZ A) (hl : i.val + 2 = l.val) :
    ∑ p ∈ Iic i, A p l = A i l := by
  apply sum_eq_single_of_mem i (by simp)
  intro p hp hn
  exact ha.far _ _ (Or.inl (by have := mem_Iic.mp hp; omega))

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

theorem Section.prefix {i j l : Fin (n + 1)} (h : Section A k σ a x y) (ha : ColumnZ A)
    (h₁ : i.val + 1 = j.val) (h₂ : j.val + 1 = l.val) (hi : i < k) (hx : 0 ≤ x) :
    (A i i - backwardMass A i) * x i + σ * (∑ p ∈ Iic i, y p) ≤
      backwardMass A j * x j - A i l * x l := by
  have hm : ∑ p ∈ Iic i, ((A *ᵥ x) p + σ * y p) = 0 :=
    sum_eq_zero fun p hp ↦ h.equation _ ((mem_Iic.mp hp).trans_lt hi)
  rw [sum_add_distrib, ← mul_sum] at hm
  linarith only [hm, ha.prefix h₁ h₂ hx]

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

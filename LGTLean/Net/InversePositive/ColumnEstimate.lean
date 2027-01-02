/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Product

/-!
# Paired column norms

Different scalar multiples of the one-norm may be appropriate
for the two coordinate spaces. They cancel in the spectral bound.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x : ι → ℝ} {a b c r : ℝ}

theorem ConnectedZ.diag_pos [Nonempty ι] (h : ConnectedZ A) (hp : PositiveRoots A)
    (pf : PerronFor ι) (i : ι) : 0 < A i i := by
  obtain ⟨v, hv, hv'⟩ := h.positive_vector hp pf
  have he : ∑ j, A i j * v j ≤ A i i * v i := by
    rw [← sum_singleton (f := fun j ↦ A i j * v j)]
    refine sum_le_sum_of_subset_of_nonpos (subset_univ _) fun j _ he ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (h.off i j (by simpa [eq_comm] using he)) (hv j).le
  exact pos_of_mul_pos_left ((hv' i).trans_le he) (hv i).le

/-- Relative bound of an operator between two scaled one-norms. -/
def Columns (A : Matrix ι ι ℝ) (a b c : ℝ) :=
  ∀ j, a * ∑ i, |A i j| ≤ c * b

theorem Columns.bound (h : Columns A a b c) (ha : 0 < a) (x : ι → ℝ) :
    a * ∑ i, |(A *ᵥ x) i| ≤ c * (b * ∑ i, |x i|) := by
  calc
    _ ≤ a * ∑ i, ∑ j, |A i j * x j| := mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _) ha.le
    _ = ∑ j, (a * ∑ i, |A i j|) * |x j| := by
      rw [sum_comm, mul_sum]
      simp only [abs_mul, ← sum_mul, mul_assoc]
    _ ≤ ∑ j, c * b * |x j| :=
      sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)
    _ = _ := by rw [← mul_sum, mul_assoc]

theorem Columns.product_le (h : Columns A a b c) (h' : Columns B b a c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hx : x ≠ 0) (he : (A * B) *ᵥ x = r • x) :
    |r| ≤ c ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hp : 0 < ∑ j, |x j| := sum_pos' (fun _ _ ↦ abs_nonneg _)
    ⟨i, mem_univ _, abs_pos.mpr hi⟩
  have hu := (h.bound ha (B *ᵥ x)).trans (mul_le_mul_of_nonneg_left (h'.bound hb x) hc)
  rw [mulVec_mulVec, he] at hu
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum] at hu
  apply le_of_mul_le_mul_right _ (mul_pos ha hp)
  rwa [mul_left_comm, sq, mul_assoc]

end ManyBody.InversePositive

end

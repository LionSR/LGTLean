/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Product

/-!
# Bounds on eigenvalues of a product from weighted column sums

For a real matrix `A` and numbers `a, b, c` let `Columns A a b c` mean `a * ∑ i, |A i j| ≤ c * b`
for every column `j`: the matrix `A` has norm at most `c` from the `ℓ¹` norm multiplied by `b` to
the `ℓ¹` norm multiplied by `a`. If `A` satisfies this, and `B` satisfies `Columns B b a c`, with
`a, b > 0` and `c ≥ 0`, the scalings cancel in the product and every real eigenvalue `r` of `A * B`
satisfies `|r| ≤ c²`. The scalings allow for factors of different size.

The file also contains the positivity of the diagonal entries of an irreducible Z-matrix
(`ConnectedZ`) with positive real eigenvalues, a consequence of the positivity of its inverse.

## Main results

* `ManyBody.InversePositive.Columns.product_le`: the bound on the eigenvalues.
* `ManyBody.InversePositive.ConnectedZ.diag_pos`: positivity of the diagonal.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x : ι → ℝ} {a b c r : ℝ}

/-- The diagonal entries of an irreducible Z-matrix with positive real eigenvalues are positive,
given the Perron–Frobenius theorem `PerronFor ι`. -/
theorem ConnectedZ.diag_pos [Nonempty ι] (h : ConnectedZ A) (hp : PositiveRoots A)
    (pf : PerronFor ι) (i : ι) : 0 < A i i := by
  obtain ⟨v, hv, hv'⟩ := h.positive_vector hp pf
  have he : ∑ j, A i j * v j ≤ A i i * v i := by
    rw [← sum_singleton (f := fun j ↦ A i j * v j)]
    refine sum_le_sum_of_subset_of_nonpos (subset_univ _) fun j _ he ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (h.off i j (by simpa [eq_comm] using he)) (hv j).le
  exact pos_of_mul_pos_left ((hv' i).trans_le he) (hv i).le

/-- For every column, `a` times the sum of the absolute values of its entries is at most `c * b`. -/
def Columns (A : Matrix ι ι ℝ) (a b c : ℝ) :=
  ∀ j, a * ∑ i, |A i j| ≤ c * b

/-- If `Columns A a b c` and `a > 0`, then `a ‖A x‖₁ ≤ c b ‖x‖₁`. -/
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

/-- If `Columns A a b c` and `Columns B b a c` with `a, b > 0` and `c ≥ 0`, every real eigenvalue
of `A * B` has absolute value at most `c²`. -/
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

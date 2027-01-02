/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisL2
import LGTLean.Net.ColumnSum
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Schur test for a symmetric operator

Let `M` be a complex vector space with a basis `b`, possibly infinite, and give it the inner product
in which `b` is orthonormal. Let `A` be a linear operator on `M` that is symmetric for this inner
product and whose matrix elements satisfy `∑_x |A_{xy}| ≤ c`, `c ≥ 0`, for every column `y`
(`ManyBody.IsColumnBounded b A c`). Then `‖A v‖ ≤ c ‖v‖` for all `v` (`ManyBody.IsL2Bounded b A c`).
By symmetry the rows satisfy the same bound, and the Cauchy–Schwarz inequality gives
`|(A v)_x|² ≤ c ∑_y |A_{xy}| |v_y|²`, which is summed over `x`.

## Main results

* `ManyBody.IsColumnBounded.isL2Bounded`: the statement above.
-/

open LGT

noncomputable section

namespace ManyBody

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}

/-- **The Schur test.** Let `c ≥ 0`. If `A` is symmetric for the inner product in which the basis
`b` is orthonormal, and the sum of the absolute values in each column of its matrix is at most `c`,
then `A` has norm at most `c`. -/
theorem IsColumnBounded.isL2Bounded {A : Module.End ℂ M} {c : ℝ} (hc : 0 ≤ c)
    (h : IsColumnBounded b A c) (hA : IsAdjoint b A A) : IsL2Bounded b A c := fun y ↦ by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_toL2, norm_sq_toL2, re_basisInner_self_eq_sum, re_basisInner_self_eq_sum]
  set s := (b.repr y).support with hs
  set t := (b.repr (A y)).support with ht
  -- the rows are the conjugates of the columns
  have hrow : ∀ x, ∑ x' ∈ s, ‖b.repr (A (b x')) x‖ ≤ c := fun x ↦ by
    refine le_trans (le_of_eq ?_) (h.sum_norm_repr_le x s)
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [← isAdjoint_iff.1 hA x x', norm_star]
  have hy : ∀ x, ‖b.repr (A y) x‖ ^ 2 ≤
      c * ∑ x' ∈ s, ‖b.repr (A (b x')) x‖ * ‖b.repr y x'‖ ^ 2 := fun x ↦ by
    have h1 : b.repr (A y) x = ∑ x' ∈ s, b.repr y x' * b.repr (A (b x')) x := by
      conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, map_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun x' _ ↦ by
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h2 : ‖b.repr (A y) x‖ ≤ ∑ x' ∈ s, ‖b.repr (A (b x')) x‖ * ‖b.repr y x'‖ := by
      rw [h1]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x' _ ↦ ?_))
      rw [norm_mul, mul_comm]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ ↦ norm_nonneg _)
      (fun x' _ ↦ by positivity) fun x' _ ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (hrow x) (Finset.sum_nonneg fun _ _ ↦ by positivity))
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum fun x _ ↦ hy x).trans ?_
  rw [← Finset.mul_sum, sq c, mul_assoc, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.sum_norm_repr_le x' _) (by positivity)

end ManyBody

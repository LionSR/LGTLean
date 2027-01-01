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

If the sums of the absolute values of the entries in the columns of a symmetric operator are at most
`c` (`ManyBody.IsColumnBounded`), the operator is bounded by `c` in the inner product in which the
basis is orthonormal (`ManyBody.IsColumnBounded.isL2Bounded`).

This file mentions no gauge theory and belongs in QICLean. It moves there with
`ManyBody.basisInner` (`LGTLean/Net/BasisInner.lean`).
-/

open LGT

noncomputable section

namespace ManyBody

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}

/-- **The Schur test**: a symmetric operator whose columns have sums of absolute values at most `c`
is bounded by `c`. -/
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

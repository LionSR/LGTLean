/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Distribution
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Generating function domination by independent tests

Bounds on simultaneous successes control the expectation of
every product of nonnegative factors that reward success.
The factors may differ across sites.

These finite-system lemmas belong with measurement in QICLean once
the subspace and weight interfaces settle.
-/

open Finset

noncomputable section

namespace ManyBody.Syndrome

variable {n J : Type*} [Fintype n] [Fintype J] [DecidableEq J]
  {p : n → ℝ} {good : n → Finset J} {a z : ℝ} {N : n → ℕ}

theorem Law.product (h : Law p good a) {u v : J → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) :
    ∑ i, (∏ j, ((if j ∈ good i then u j else 0) + v j)) * p i ≤
      ∏ j, (u j * a + v j) := by
  simp_rw [prod_add _ _ univ, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun R _ ↦ ?_
  have he (i : n) :
      (∏ j ∈ R, if j ∈ good i then u j else 0) * (∏ j ∈ univ \ R, v j) * p i =
        ((∏ j ∈ R, u j) * ∏ j ∈ univ \ R, v j) *
          (if R ⊆ good i then p i else 0) := by
    rw [prod_ite_zero]
    split_ifs <;> simp <;> grind
  simp_rw [he]
  rw [← mul_sum, ← sum_filter, prod_mul_distrib, prod_const, mul_right_comm _ (_ ^ _)]
  exact mul_le_mul_of_nonneg_left (h.joint R)
    (mul_nonneg (prod_nonneg fun j _ ↦ hu j) (prod_nonneg fun j _ ↦ hv j))

/-- Give each failed test a discount in `[0,1]`. -/
theorem Law.discount (h : Law p good a) {v : J → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hv' : ∀ j, v j ≤ 1) :
    ∑ i, (∏ j, if j ∈ good i then 1 else v j) * p i ≤
      ∏ j, ((1 - v j) * a + v j) := by
  have he (i : n) (j : J) :
      (if j ∈ good i then 1 - v j else 0) + v j = if j ∈ good i then 1 else v j := by
    split <;> simp
  simpa only [he] using h.product (fun j ↦ sub_nonneg.2 (hv' j)) hv

end ManyBody.Syndrome

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Moment

/-!
# A lower-tail bound without negative association

An arbitrary nonnegative integer cost may be used, provided it
counts at least the number of failed tests.

These finite-system lemmas belong with measurement in QICLean once
the subspace and weight interfaces settle.
-/

open Finset

noncomputable section

namespace ManyBody.Syndrome

variable {n J : Type*} [Fintype n] [Fintype J] [DecidableEq J]
  {p : n → ℝ} {good : n → Finset J} {a z : ℝ} {N : n → ℕ}

theorem Law.moment (h : Law p good a)
    (hc : ∀ i, (good i).card + N i ≥ Fintype.card J)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∑ i, z ^ N i * p i ≤ ((1 - z) * a + z) ^ Fintype.card J := by
  have hm := h.discount (v := fun _ ↦ z) (fun _ ↦ hz) (fun _ ↦ hz')
  rw [prod_const, card_univ] at hm
  refine le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (h.nonneg i)) hm
  rw [prod_ite, prod_const, one_pow, one_mul, prod_const]
  apply pow_le_pow_of_le_one hz hz'
  have hh := card_filter_add_card_filter_not (s := (univ : Finset J)) (· ∈ good i)
  rw [filter_mem_eq_inter, univ_inter, card_univ] at hh
  have := hc i
  omega

/-- A Chernoff bound at any discount, including zero at the ground level. -/
theorem Law.tail (h : Law p good a) (hc : ∀ i, (good i).card + N i ≥ Fintype.card J)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (k : ℕ) :
    z ^ k * (∑ i with N i ≤ k, p i) ≤ ((1 - z) * a + z) ^ Fintype.card J := by
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hz hz' (mem_filter.1 hi).2) (h.nonneg _)) ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i _ _ ↦ mul_nonneg (pow_nonneg hz _) (h.nonneg i))).trans (h.moment hc hz hz')

end ManyBody.Syndrome

end

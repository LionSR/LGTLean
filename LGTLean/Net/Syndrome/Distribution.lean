/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests with bounded joint success

These estimates need no independence. They only use the upper bound
for the probability that every member of a specified subset passes.

These finite-system lemmas belong with measurement in QICLean once
the subspace and weight interfaces settle.
-/

open Finset

noncomputable section

namespace ManyBody.Syndrome

variable {n J : Type*} [Fintype n] [Fintype J] [DecidableEq J]
  {p : n → ℝ} {good : n → Finset J} {a z : ℝ} {N : n → ℕ}

/-- Uniform upper bounds on all simultaneous success probabilities. -/
structure Law (p : n → ℝ) (good : n → Finset J) (a : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  joint : ∀ R : Finset J, (∑ i with R ⊆ good i, p i) ≤ a ^ R.card

/-- The mean number of successes is at most `a` times the number of tests. -/
theorem Law.success (h : Law p good a) :
    ∑ i, ((good i).card : ℝ) * p i ≤ Fintype.card J * a := by
  have hi (i : n) : ((good i).card : ℝ) * p i =
      ∑ j, if j ∈ good i then p i else 0 := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  simp_rw [hi]
  rw [sum_comm]
  have hh (j : J) : (∑ i, if j ∈ good i then p i else 0) ≤ a := by
    simpa [sum_filter] using h.joint {j}
  simpa using sum_le_sum (s := univ) (fun j _ ↦ hh j)

/-- Lower bound on any observable paying at least one unit for
each failed test. -/
theorem Law.mean (h : Law p good a) (hc : ∀ i, (good i).card + N i ≥ Fintype.card J) :
    (1 - a) * Fintype.card J ≤ ∑ i, (N i : ℝ) * p i := by
  have h₁ : (Fintype.card J : ℝ) ≤
      ∑ i, ((good i).card + (N i : ℝ)) * p i := by
    calc
      _ = ∑ i, (Fintype.card J : ℝ) * p i := by rw [← mul_sum, h.total, mul_one]
      _ ≤ _ := sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) (h.nonneg i)
  simp only [add_mul, sum_add_distrib] at h₁
  linarith only [h₁, h.success]

end ManyBody.Syndrome

end

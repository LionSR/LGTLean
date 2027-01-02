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
# Tests whose joint success probabilities are bounded by powers

Let `p` be a probability distribution on a finite set `n` of outcomes, and let `J` be a finite set
of tests. The outcome `i` passes the tests in `good i`. The hypothesis of this file,
`Law p good a`, is

    p {i | R ⊆ good i} ≤ a ^ |R|   for every set R of tests.

It bounds only the probabilities that all tests of a given set are passed; independence of the
tests is not assumed. It follows that the mean number of passed tests is at most `a |J|`. If `N i`
is a cost with `N i ≥ |J| - |good i|`, one unit at least for each failed test, then its mean is at
least `(1 - a) |J|`.

## Main definitions

* `ManyBody.Syndrome.Law`: the bound on joint successes.

## Main results

* `ManyBody.Syndrome.Law.success`: the upper bound on the mean number of successes.
* `ManyBody.Syndrome.Law.mean`: the lower bound on the mean cost.
-/

open Finset

noncomputable section

namespace ManyBody.Syndrome

variable {n J : Type*} [Fintype n] [Fintype J] [DecidableEq J]
  {p : n → ℝ} {good : n → Finset J} {a z : ℝ} {N : n → ℕ}

/-- The weights `p` form a probability distribution on the outcomes `n`, and for every finite set
`R` of tests the probability that all tests in `R` are passed is at most `a ^ |R|`. The tests
passed at the outcome `i` are those in `good i`. -/
structure Law (p : n → ℝ) (good : n → Finset J) (a : ℝ) : Prop where
  /-- The weights are nonnegative. -/
  nonneg : ∀ i, 0 ≤ p i
  /-- The weights add up to one. -/
  total : ∑ i, p i = 1
  /-- All tests in `R` are passed with probability at most `a ^ |R|`. -/
  joint : ∀ R : Finset J, (∑ i with R ⊆ good i, p i) ≤ a ^ R.card

/-- The mean number of passed tests is at most `a` times the number of tests. -/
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

/-- If the cost `N i` is at least the number of tests failed at the outcome `i`, then the mean
cost is at least `(1 - a) |J|`, where `|J|` is the number of tests. -/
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

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Moment

/-!
# A lower-tail bound for the number of failed tests

Let `p` be a probability distribution on a finite set of outcomes `i`, and let `good i` be the set
of the tests in the finite set `J` that are passed at the outcome `i`. Assume `Law p good a`: for
every set `R` of tests, all of them are passed with probability at most `a ^ |R|`. Let `N i` be a
natural number that is at least the number of tests failed at `i`. For `0 ≤ z ≤ 1`,

    𝔼 (z ^ N) ≤ ((1 - z) a + z) ^ |J|,
    z ^ k * p (N ≤ k) ≤ ((1 - z) a + z) ^ |J|   for every k.

The second line is the exponential Markov inequality applied to the first. Neither independence
nor negative association of the tests is assumed. At `z = 0` and `k = 0` the second line reads
`p (N = 0) ≤ a ^ |J|`, since `0 ^ 0 = 1`.

## Main results

* `ManyBody.Syndrome.Law.moment`: the bound on the generating function of `N`.
* `ManyBody.Syndrome.Law.tail`: the bound on the lower tail of `N`.
-/

open Finset

noncomputable section

namespace ManyBody.Syndrome

variable {n J : Type*} [Fintype n] [Fintype J] [DecidableEq J]
  {p : n → ℝ} {good : n → Finset J} {a z : ℝ} {N : n → ℕ}

/-- If `N i` is at least the number of tests failed at the outcome `i`, then the mean of `z ^ N`
is at most `((1 - z) a + z) ^ |J|` for `0 ≤ z ≤ 1`, where `|J|` is the number of tests. -/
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

/-- If `N i` is at least the number of tests failed at the outcome `i`, then
`z ^ k * p (N ≤ k) ≤ ((1 - z) a + z) ^ |J|` for all `0 ≤ z ≤ 1` and all `k`. The value `z = 0` is
allowed, with `0 ^ 0 = 1`. -/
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

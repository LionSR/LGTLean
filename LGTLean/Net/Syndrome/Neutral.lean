/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Signs
import LGTLean.Net.Syndrome.Moment

/-!
# The distribution of defects with one global constraint

Let `S` be a finite set of sites and let `G` be a finite group of order `q`. Choose the charges of
all but one site of `S` independently and uniformly in `G`, and the last one so that the product
of all charges is `1`. A site is defective if its charge is not `1`. On a proper subset `R` of `S`
there is no defect with probability `q ^ (-|R|)`, as for independent sites; on all of `S` with
probability `q ^ (1 - |S|)` instead of `q ^ (-|S|)`.

The structure `Neutral p bad S q` expresses this for weights `p i` on a finite type of outcomes
and sets of defects `bad i`, without mentioning a group: for every `R ⊆ S`

    q ^ |S| * ∑ (p i, over the i with R ∩ bad i = ∅) = q ^ |S \ R| + (q - 1) [R = S].

Nonnegativity of `p` is not assumed. For `S` nonempty the case `R = ∅` says that the total weight
is one.

These numbers determine the joint distribution of the defects: for all real `a j` and `b j`,

    q ^ |S| * 𝔼 ∏_{j ∈ S} (b j if j is defective, a j otherwise)
      = ∏_{j ∈ S} (a j + (q - 1) b j) + (q - 1) ∏_{j ∈ S} (a j - b j).

The proof expands the product over the subsets of `S`.

## Main definitions

* `ManyBody.Syndrome.Neutral`: the hypothesis on the weights.

## Main results

* `ManyBody.Syndrome.Neutral.product`: the generating function.
-/

open Finset

namespace ManyBody.Syndrome

variable {n J : Type*} [Fintype n] [DecidableEq J]
  {p : n → ℝ} {bad : n → Finset J} {S B : Finset J} {q : ℕ}

/-- Weights `p` on a finite type of outcomes, with sets of defects `bad i ⊆ S`, for which the
weight of the outcomes without a defect in `R` is `q ^ (-|R|)` for every proper subset `R` of `S`,
and `q ^ (1 - |S|)` for `R = S`. This is the distribution of the nontrivial charges of a uniformly
random family in a group of order `q` with product one. Nonnegativity of `p` is not required. -/
structure Neutral (p : n → ℝ) (bad : n → Finset J) (S : Finset J) (q : ℕ) : Prop where
  /-- The number `q` is positive. -/
  pos : 0 < q
  /-- Outcomes of nonzero weight have defects only in `S`. -/
  support : ∀ i, p i ≠ 0 → bad i ⊆ S
  /-- The weight of the outcomes without a defect in `R ⊆ S`, multiplied by `q ^ |S|` to avoid
  divisions. -/
  joint : ∀ R ⊆ S, (q : ℝ) ^ S.card * (∑ i with Disjoint R (bad i), p i) =
    (q : ℝ) ^ (S \ R).card + if R = S then (q : ℝ) - 1 else 0

private theorem expand (u v : J → ℝ) :
    ∑ i, (∏ j ∈ S, ((if j ∈ bad i then 0 else u j) + v j)) * p i =
      ∑ R ∈ S.powerset, ((∏ j ∈ R, u j) * ∏ j ∈ S \ R, v j) *
        (∑ i with Disjoint R (bad i), p i) := by
  simp_rw [prod_add _ _ S, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun R _ ↦ ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hd : Disjoint R (bad i)
  · have he : (∏ j ∈ R, if j ∈ bad i then 0 else u j) = ∏ j ∈ R, u j :=
      prod_congr rfl fun _ hj ↦ ite_eq_right (disjoint_left.1 hd hj)
    rw [he, ite_eq_left hd]
  obtain ⟨j, hj, hh⟩ := not_disjoint_iff.1 hd
  rw [prod_eq_zero hj, ite_eq_right hd, mul_zero, zero_mul, zero_mul]
  exact ite_eq_left hh

/-- The generating function in the variables of the expansion: with a factor `u j + v j` for each
site `j ∈ S` without a defect and `v j` for each defective site, `q ^ |S|` times the mean of the
product is `∏_{j ∈ S} (u j + q v j) + (q - 1) ∏_{j ∈ S} u j`. -/
theorem Neutral.expand (h : Neutral p bad S q) (u v : J → ℝ) :
    (q : ℝ) ^ S.card * (∑ i, (∏ j ∈ S, ((if j ∈ bad i then 0 else u j) + v j)) * p i) =
      (∏ j ∈ S, (u j + q * v j)) + (q - 1) * ∏ j ∈ S, u j := by
  rw [Syndrome.expand, mul_sum, prod_add]
  let c (R : Finset J) := (∏ j ∈ R, u j) * ∏ j ∈ S \ R, v j
  have hh (R : Finset J) (hR : R ∈ S.powerset) :
      (q : ℝ) ^ S.card * (c R * ∑ i with Disjoint R (bad i), p i) =
        (∏ j ∈ R, u j) * (∏ j ∈ S \ R, (q : ℝ) * v j) +
          if R = S then (q - 1) * ∏ j ∈ S, u j else 0 := by
    rw [mul_left_comm, h.joint _ (mem_powerset.1 hR), mul_add, prod_mul_distrib, prod_const]
    unfold c
    split
    · subst R
      simp
      ring
    · ring
  rw [sum_congr rfl hh, sum_add_distrib]
  simp

/-- With a factor `a j` for each site `j ∈ S` without a defect and `b j` for each defective site,
`q ^ |S|` times the mean of the product is
`∏_{j ∈ S} (a j + (q - 1) b j) + (q - 1) ∏_{j ∈ S} (a j - b j)`. -/
theorem Neutral.product (h : Neutral p bad S q) (a b : J → ℝ) :
    (q : ℝ) ^ S.card * (∑ i, (∏ j ∈ S, if j ∈ bad i then b j else a j) * p i) =
      (∏ j ∈ S, (a j + (q - 1) * b j)) + (q - 1) * ∏ j ∈ S, (a j - b j) := by
  have he (i) (j) :
      (if j ∈ bad i then 0 else a j - b j) + b j = if j ∈ bad i then b j else a j := by
    split <;> simp
  have ha (j) : a j - b j + q * b j = a j + (q - 1) * b j := by ring
  simpa only [he, ha] using h.expand (fun j ↦ a j - b j) b

end ManyBody.Syndrome

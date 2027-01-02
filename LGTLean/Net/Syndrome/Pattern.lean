/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Neutral

/-!
# The probability of a given set of defects under one global constraint

Let `p` be weights on a finite type of outcomes and `bad i ⊆ S` the sets of defects, satisfying
`Neutral p bad S q`: for `R ⊆ S` the weight of the outcomes without a defect in `R` is
`q ^ (-|R|)` if `R ≠ S`, and `q ^ (1 - |S|)` if `R = S`. This is the distribution of the
nontrivial charges of a random family in a group of order `q` with product one.

Then each `B ⊆ S` is the set of defects with weight `q ^ (-|S|) * pattern q |B|`, where
`pattern q k = (q - 1) ^ k + (-1) ^ k (q - 1)`. In particular `pattern q 1 = 0`, so the outcomes
with exactly one defect at a given site have total weight zero. For a function `f` of the number of
defects, with `ways q n k = n.choose k * pattern q k`,

    q ^ |S| * ∑ i, f |bad i| * p i = ∑ k ∈ {0, …, |S|}, ways q |S| k * f k.

The first statement is the generating function `Neutral.product` with the factors `1` on the
defects in `B` and the sites without a defect outside `B`, and `0` otherwise.

## Main results

* `ManyBody.Syndrome.Neutral.exact_set`: the weight of a given set of defects.
* `ManyBody.Syndrome.Neutral.levels`: the mean of a function of the number of defects.
-/

open Finset

namespace ManyBody.Syndrome

variable {n J : Type*} [Fintype n] [DecidableEq J]
  {p : n → ℝ} {bad : n → Finset J} {S B : Finset J} {q : ℕ}

private theorem restrict_eq (h : Neutral p bad S q) (hB : B ⊆ S) (i : n) (hp : p i ≠ 0) :
    (∀ j ∈ S, (j ∈ bad i ↔ j ∈ B)) ↔ bad i = B := by
  refine ⟨fun he ↦ ?_, fun he _ _ ↦ by rw [he]⟩
  exact Subset.antisymm (fun j hj ↦ (he j (h.support i hp hj)).1 hj)
    (fun j hj ↦ (he j (hB hj)).2 hj)

/-- For `B ⊆ S`, the weight of the outcomes whose set of defects is exactly `B`, multiplied by
`q ^ |S|`, is `pattern q |B|`. It depends only on the number of defects, and vanishes if there is
exactly one. -/
theorem Neutral.exact_set (h : Neutral p bad S q) (hB : B ⊆ S) :
    (q : ℝ) ^ S.card * (∑ i with bad i = B, p i) = pattern q B.card := by
  let a (j : J) : ℝ := if j ∈ B then 0 else 1
  let b (j : J) : ℝ := if j ∈ B then 1 else 0
  have h₁ (j) : a j + (q - 1) * b j = if j ∈ B then (q : ℝ) - 1 else 1 := by
    by_cases hj : j ∈ B <;> simp [a, b, hj]
  have h₂ (j) : a j - b j = if j ∈ B then (-1 : ℝ) else 1 := by
    by_cases hj : j ∈ B <;> simp [a, b, hj]
  have hh (i) (j) : (if j ∈ bad i then b j else a j) =
      if (j ∈ bad i ↔ j ∈ B) then 1 else 0 := by
    by_cases hj : j ∈ B <;> by_cases he : j ∈ bad i <;> simp [a, b, hj, he]
  have he (i) :
      (∏ j ∈ S, if j ∈ bad i then b j else a j) * p i = if bad i = B then p i else 0 := by
    by_cases hp : p i = 0
    · simp [hp]
    simp_rw [hh, prod_boole, restrict_eq h hB i hp]
    split <;> simp
  have ht := h.product a b
  simp_rw [he, h₁, h₂] at ht
  rw [← sum_filter, prod_ite_mem, prod_ite_mem, inter_eq_right.2 hB, prod_const,
    prod_const] at ht
  exact ht.trans (pattern_formula h.pos _).symm

/-- For every function `f`, `q ^ |S|` times the mean of `f` of the number of defects is the sum of
`ways q |S| k * f k` over `0 ≤ k ≤ |S|`. -/
theorem Neutral.levels (h : Neutral p bad S q) (f : ℕ → ℝ) :
    (q : ℝ) ^ S.card * ∑ i, f (bad i).card * p i =
      ∑ k ∈ range (S.card + 1), (ways q S.card k : ℝ) * f k := by
  have he (i) : ∑ B ∈ S.powerset, (if bad i = B then f B.card * p i else 0) =
      f (bad i).card * p i := by
    by_cases hp : p i = 0
    · simp [hp]
    rw [sum_ite_eq, ite_eq_left (mem_powerset.2 (h.support i hp))]
  simp_rw [← he]
  rw [sum_comm, mul_sum]
  have hs (B) (hb : B ∈ S.powerset) :
      (q : ℝ) ^ S.card * (∑ i, if bad i = B then f (B : Finset J).card * p i else 0) =
        (pattern q B.card : ℝ) * f B.card := by
    rw [← sum_filter, ← mul_sum, mul_left_comm, h.exact_set (mem_powerset.1 hb), mul_comm]
  rw [sum_congr rfl hs, sum_powerset_apply_card (fun k ↦ (pattern q k : ℝ) * f k)]
  simp [ways, nsmul_eq_mul, mul_assoc]

end ManyBody.Syndrome

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Pattern

/-!
# The mean number of defects under one global constraint

Let `p` be weights on a finite type of outcomes and `bad i ⊆ S` the sets of defects, satisfying
`Neutral p bad S q`: for `R ⊆ S` the weight of the outcomes without a defect in `R` is
`q ^ (-|R|)` if `R ≠ S`, and `q ^ (1 - |S|)` if `R = S`. This is the distribution of the
nontrivial charges of a random family in a group of order `q` with product one.

If `S` has at least two sites, each site of `S` is free of a defect with weight `1 / q`, and if
the weights add up to one the mean number of defects is `|S| (1 - 1 / q)`. Both values are those
of independent sites.

## Main results

* `ManyBody.Syndrome.Neutral.marginal`: the weight of the absence of a defect at one site.
* `ManyBody.Syndrome.Neutral.mean`: the mean number of defects.
-/

open Finset

namespace ManyBody.Syndrome

variable {n J : Type*} [Fintype n] [DecidableEq J]
  {p : n → ℝ} {bad : n → Finset J} {S B : Finset J} {q : ℕ}

/-- If `|S| ≥ 2`, the outcomes without a defect at a given site of `S` have total weight `1 / q`. -/
theorem Neutral.marginal (h : Neutral p bad S q) (hs : 1 < S.card) {j : J} (hj : j ∈ S) :
    ∑ i with j ∉ bad i, p i = (q : ℝ)⁻¹ := by
  have he := h.joint _ (singleton_subset_iff.2 hj)
  have hn : {j} ≠ S := by rintro rfl; simp at hs
  rw [ite_eq_right hn, add_zero, sdiff_singleton_eq_erase, card_erase_of_mem hj] at he
  have hq : (0 : ℝ) < q := by exact_mod_cast h.pos
  simp only [disjoint_singleton_left] at he
  apply mul_left_cancel₀ (pow_ne_zero S.card hq.ne')
  rw [he]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ S.card by omega), pow_succ]
  rw [mul_inv_cancel_right₀ hq.ne']

/-- If `|S| ≥ 2` and the weights add up to one, the mean number of defects is `|S| (1 - 1 / q)`. -/
theorem Neutral.mean (h : Neutral p bad S q) (hs : 1 < S.card) (ht : ∑ i, p i = 1) :
    ∑ i, (bad i).card * p i = S.card * (1 - (q : ℝ)⁻¹) := by
  have he (i) : (bad i).card * p i =
      ∑ j ∈ S, (p i - if j ∉ bad i then p i else 0) := by
    by_cases hp : p i = 0
    · simp [hp]
    have hh (j) : (p i - if j ∉ bad i then p i else 0) = if j ∈ bad i then p i else 0 := by
      by_cases hj : j ∈ bad i <;> simp [hj]
    simp_rw [hh]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (h.support i hp),
      sum_const, nsmul_eq_mul]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ S, (1 - (q : ℝ)⁻¹) := by
      refine sum_congr rfl fun j hj ↦ ?_
      rw [sum_sub_distrib, ht, ← sum_filter, h.marginal hs hj]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end ManyBody.Syndrome

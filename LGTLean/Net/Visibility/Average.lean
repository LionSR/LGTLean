/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Reject

/-!
# Averaging tests for a changed site

Let `a` be a configuration in the product basis `Config X` of a system with finite set of sites
`V`. For a set `S` of sites and a vector `v`, `loss a S v` is the total weight `∑ ‖v x‖ ^ 2` of
the configurations `x` with `x i ≠ a i` for some `i ∈ S`.

Let `R j`, for `j` in a finite type `I`, be sets of sites such that every site lies in at least
`m` of them. A configuration `x ≠ a` differs from `a` at some site, so it is counted by at least
`m` of the tests `loss a (R j)`. Hence, for a vector `v` with `v a = 0`,

    m ‖v‖ ^ 2 ≤ ∑ j, loss a (R j) v.

Now let `v` and `w` be unit vectors with `w a = 0` whose tests are related by
`loss a (R j) w ≤ loss a (R j) v + δ j`. Since `loss a (R j) v ≤ 1 - ‖v a‖ ^ 2`, one gets
`m ≤ |I| (1 - ‖v a‖ ^ 2) + ∑ j, δ j`. So if the tests cannot tell `v` from a vector without the
component `a`, the vector `v` itself has little weight on `a`.

## Main results

* `ManyBody.Visibility.average_lower`: the lower bound for a vector without the component `a`.
* `ManyBody.Visibility.average`: the comparison of two vectors.
-/

open Finset Matrix ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S K : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {U O : Matrix (Config X) (Config X) ℂ} {a : Config X}
  {v w : EuclideanSpace ℂ (Config X)} {m d : ℕ} {ε : ℝ}

local notation "𝒳" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable {R : I → Finset V}

omit [∀ v, DecidableEq (X v)] in
/-- If every site lies in at least `m` of the sets `R j` and `v a = 0`, then the weights
`loss a (R j) v` add up to at least `m ‖v‖ ^ 2`. -/
theorem average_lower (hc : ∀ i, m ≤ (univ.filter fun j ↦ i ∈ R j).card)
    (h : v a = 0) :
    m * ‖v‖ ^ 2 ≤ ∑ j, loss a (R j) v := by
  classical
  rw [EuclideanSpace.norm_sq_eq, mul_sum]
  simp only [loss]
  rw [sum_comm]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases he : x = a
  · simp [he, h]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  have hh : m ≤ (univ.filter fun j ↦ Changed a (R j) x).card := by
    refine (hc i).trans (card_le_card ?_)
    intro j hj
    exact mem_filter.2 ⟨mem_univ _, i, (mem_filter.1 hj).2, hi⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _)

omit [∀ v, DecidableEq (X v)] in
/-- Let every site lie in at least `m` of the sets `R j`, `j ∈ I`. If `v` and `w` are unit
vectors, `w a = 0` and `loss a (R j) w ≤ loss a (R j) v + δ j` for every `j`, then
`m ≤ |I| (1 - ‖v a‖ ^ 2) + ∑ j, δ j`. -/
theorem average (hc : ∀ i, m ≤ (univ.filter fun j ↦ i ∈ R j).card)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ha : w a = 0) (δ : I → ℝ)
    (hd : ∀ j, loss a (R j) w ≤ loss a (R j) v + δ j) :
    (m : ℝ) ≤ Fintype.card I * (1 - ‖v a‖ ^ 2) + ∑ j, δ j := by
  have h := average_lower hc ha
  rw [hw, one_pow, mul_one] at h
  refine (h.trans (sum_le_sum fun j _ ↦ hd j)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add_left
  have hh (j : I) : loss a (R j) v ≤ 1 - ‖v a‖ ^ 2 := by
    have he := loss_le a (R j) v
    rwa [hv, one_pow, ← le_sub_iff_add_le] at he
  simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum
    (s := univ) (fun j _ ↦ hh j)

end ManyBody.Visibility

end

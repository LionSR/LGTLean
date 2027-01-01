/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Independent choices and disjoint blocks

A subset `K` of a finite set has the weight `∏_i (A i` if `i ∈ K`, and `B i` if not`)`, `A, B ≥ 0`
(`LGT.ProductBlocks.weight`). So the elements belong to `K` independently.

* `LGT.ProductBlocks.sum_hit_le`: **`K` meets all the disjoint blocks `F j`, `j ∈ I`,** with at most
  the part `∏_j Σ_{i ∈ F j} η i` of the total weight, if `A i ≤ η i (A i + B i)`.
* `LGT.ProductBlocks.sum_avoid_le`: `K` avoids a set `S` with at most the part `∏_{i ∈ S} θ i`, if
  `B i ≤ θ i (A i + B i)`.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

namespace LGT.ProductBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of a set of independent choices. -/
def weight (A B : ι → ℝ) (K : Finset ι) : ℝ := ∏ i, if i ∈ K then A i else B i

theorem weight_nonneg {A B : ι → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (K : Finset ι) :
    0 ≤ weight A B K := prod_nonneg fun i _ ↦ by split_ifs <;> [exact hA i; exact hB i]

theorem sum_weight (A B : ι → ℝ) : ∑ K, weight A B K = ∏ i, (A i + B i) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun K _ ↦ ?_
  rw [weight, prod_ite]
  congr 2 <;> ext <;> simp

/-- The sets that contain an element. -/
theorem ite_mem_mul_weight (A B : ι → ℝ) (i : ι) (K : Finset ι) :
    (if i ∈ K then weight A B K else 0) = weight A (Function.update B i 0) K := by
  by_cases h : i ∈ K
  · rw [ite_eq_left h]
    refine prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ K
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, Function.update_of_ne fun h' ↦ hj (by rwa [h'])]
  · rw [ite_eq_right h]
    exact (prod_eq_zero (mem_univ i) (by rw [ite_eq_right h, Function.update_self])).symm

theorem prod_update_le {A B : ι → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) {i : ι} {η : ℝ}
    (h : A i ≤ η * (A i + B i)) :
    ∏ j, (A j + Function.update B i 0 j) ≤ η * ∏ j, (A j + B j) := by
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j ↦ A j + B j) (mem_univ i),
    Function.update_self, add_zero, ← mul_assoc]
  have h1 : ∏ j ∈ univ.erase i, (A j + Function.update B i 0 j) =
      ∏ j ∈ univ.erase i, (A j + B j) := prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h1]
  exact mul_le_mul_of_nonneg_right h (prod_nonneg fun j _ ↦ add_nonneg (hA j) (hB j))

open scoped Classical in
/-- **All blocks are met.** -/
theorem sum_hit_le {J : Type*} {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i) (F : J → Finset ι) (I : Finset J) :
    ∀ {A B : ι → ℝ}, (∀ i, 0 ≤ A i) → (∀ i, 0 ≤ B i) →
      (∀ j ∈ I, ∀ j' ∈ I, j ≠ j' → Disjoint (F j) (F j')) →
      (∀ j ∈ I, ∀ i ∈ F j, A i ≤ η i * (A i + B i)) →
      ∑ K, (if ∀ j ∈ I, ∃ i ∈ F j, i ∈ K then weight A B K else 0) ≤
        (∏ j ∈ I, ∑ i ∈ F j, η i) * ∏ i, (A i + B i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro A B _ _ _ _
    simp [sum_weight]
  | insert j I hj ih =>
    intro A B hA hB hd h
    have h0 : 0 ≤ ∏ j ∈ I, ∑ i ∈ F j, η i := prod_nonneg fun j _ ↦ sum_nonneg fun i _ ↦ hη i
    calc _ ≤ ∑ K, ∑ i ∈ F j, (if ∀ j ∈ I, ∃ i ∈ F j, i ∈ K then
          weight A (Function.update B i 0) K else 0) := sum_le_sum fun K _ ↦ by
          have h1 : ∀ i, 0 ≤ weight A (Function.update B i 0) K := fun i ↦ by
            rw [← ite_mem_mul_weight]
            have := weight_nonneg hA hB K
            split_ifs <;> first | exact this | exact le_rfl
          by_cases h3 : ∀ j ∈ I, ∃ i ∈ F j, i ∈ K
          · simp only [ite_eq_left h3]
            split_ifs with h2
            · obtain ⟨i, hi, hiK⟩ := h2 j (mem_insert_self j I)
              refine le_trans (le_of_eq ?_) (single_le_sum
                (f := fun i ↦ weight A (Function.update B i 0) K) (fun i _ ↦ h1 i) hi)
              rw [← ite_mem_mul_weight, ite_eq_left hiK]
            · exact sum_nonneg fun i _ ↦ h1 i
          · rw [ite_eq_right fun h2 ↦ h3 fun j' hj' ↦ h2 j' (mem_insert_of_mem hj')]
            simp [h3]
      _ = ∑ i ∈ F j, ∑ K, (if ∀ j ∈ I, ∃ i ∈ F j, i ∈ K then
          weight A (Function.update B i 0) K else 0) := sum_comm
      _ ≤ ∑ i ∈ F j, (∏ j ∈ I, ∑ i ∈ F j, η i) * (η i * ∏ i, (A i + B i)) :=
          sum_le_sum fun i hi ↦ by
            refine (ih hA (fun k ↦ ?_) (fun j₁ h₁ j₂ h₂ ↦ hd j₁ (mem_insert_of_mem h₁) j₂
              (mem_insert_of_mem h₂)) fun j' hj' k hk ↦ ?_).trans
                (mul_le_mul_of_nonneg_left (prod_update_le hA hB
                  (h j (mem_insert_self j I) i hi)) h0)
            · by_cases hk : k = i
              · rw [hk, Function.update_self]
              · rw [Function.update_of_ne hk]; exact hB k
            · have hne : k ≠ i := fun h' ↦ disjoint_left.1 (hd j' (mem_insert_of_mem hj') j
                (mem_insert_self j I) fun h'' ↦ hj (h'' ▸ hj')) hk (h' ▸ hi)
              rw [Function.update_of_ne hne]
              exact h j' (mem_insert_of_mem hj') k hk
      _ = _ := by
          rw [prod_insert hj, ← mul_sum, ← sum_mul]
          ring

/-- The same bound for an event in which all blocks are met. -/
theorem sum_hit_le_of {J : Type*} {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i) (F : J → Finset ι)
    (I : Finset J) {A B : ι → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hd : ∀ j ∈ I, ∀ j' ∈ I, j ≠ j' → Disjoint (F j) (F j'))
    (h : ∀ j ∈ I, ∀ i ∈ F j, A i ≤ η i * (A i + B i)) {P : Finset ι → Prop} [DecidablePred P]
    (hP : ∀ K, P K → ∀ j ∈ I, ∃ i ∈ F j, i ∈ K) :
    ∑ K, (if P K then weight A B K else 0) ≤
      (∏ j ∈ I, ∑ i ∈ F j, η i) * ∑ K, weight A B K := by
  classical
  rw [sum_weight]
  refine (sum_le_sum fun K _ ↦ ?_).trans (sum_hit_le hη F I hA hB hd h)
  have h0 := weight_nonneg hA hB K
  by_cases hK : P K
  · rw [ite_eq_left hK, ite_eq_left (hP K hK)]
  · rw [ite_eq_right hK]
    split_ifs <;> first | exact h0 | exact le_rfl

/-- **A set is avoided.** -/
theorem sum_avoid_le {A B θ : ι → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (S : Finset ι) (h : ∀ i ∈ S, B i ≤ θ i * (A i + B i)) :
    ∑ K, (if ∀ i ∈ S, i ∉ K then weight A B K else 0) ≤ (∏ i ∈ S, θ i) * ∏ i, (A i + B i) := by
  have h1 : ∀ K, (if ∀ i ∈ S, i ∉ K then weight A B K else 0) =
      weight (fun i ↦ if i ∈ S then 0 else A i) B K := fun K ↦ by
    split_ifs with h2
    · refine prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ K
      · simp only [ite_eq_left hi]
        rw [ite_eq_right fun h' ↦ h2 i h' hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
    · push Not at h2
      obtain ⟨i, hi, hiK⟩ := h2
      exact (prod_eq_zero (mem_univ i) (by simp only [ite_eq_left hiK, ite_eq_left hi])).symm
  rw [sum_congr rfl fun K _ ↦ h1 K, sum_weight]
  have h2 : (∏ i ∈ S, θ i) = ∏ i, if i ∈ S then θ i else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [h2, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · split_ifs
    · rw [zero_add]; exact hB i
    · exact add_nonneg (hA i) (hB i)
  · split_ifs with hi
    · rw [zero_add]; exact h i hi
    · rw [one_mul]

/-- The same bound for an event in which the set is avoided. -/
theorem sum_avoid_le_of {A B θ : ι → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (S : Finset ι) (h : ∀ i ∈ S, B i ≤ θ i * (A i + B i)) {P : Finset ι → Prop} [DecidablePred P]
    (hP : ∀ K, P K → ∀ i ∈ S, i ∉ K) :
    ∑ K, (if P K then weight A B K else 0) ≤ (∏ i ∈ S, θ i) * ∑ K, weight A B K := by
  rw [sum_weight]
  refine (sum_le_sum fun K _ ↦ ?_).trans (sum_avoid_le hA hB S h)
  have h0 := weight_nonneg hA hB K
  by_cases hK : P K
  · rw [ite_eq_left hK, ite_eq_left (hP K hK)]
  · rw [ite_eq_right hK]
    split_ifs <;> first | exact h0 | exact le_rfl

end LGT.ProductBlocks

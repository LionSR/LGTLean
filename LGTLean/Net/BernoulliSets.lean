/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent open elements

* `LGT.SpinClusters.bernoulli`: the probability of a set of open elements, if the elements are open
  independently with the probabilities `p e`, and its lattice condition
  `LGT.SpinClusters.bernoulli_mul_le` for `p ≤ p'`.
* `LGT.SpinClusters.sum_mul_sum_le`: the inequality of Holley without normalisation.
* `LGT.SpinClusters.valuesOn`: the condition that the elements of a set have given values, and
  `LGT.SpinClusters.outerValues`: the probabilities if the values outside a set are given.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E]

variable (p : E → ℝ)

/-- The product of the probabilities. -/
def bernoulli (O : Finset E) : ℝ := ∏ e, if e ∈ O then p e else 1 - p e

variable {p} {p' : E → ℝ}

theorem bernoulli_nonneg (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (O : Finset E) :
    0 ≤ bernoulli p O := prod_nonneg fun e _ ↦ by
  split_ifs
  exacts [hp e, sub_nonneg.2 (hp1 e)]

theorem bernoulli_mul_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (a b : Finset E) :
    bernoulli p a * bernoulli p' b ≤ bernoulli p (a ∩ b) * bernoulli p' (a ∪ b) := by
  simp only [bernoulli, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_
  · have h1 := hp e
    have h2 := hp1 e
    have h3 := h e
    split_ifs <;> apply mul_nonneg <;> linarith
  · have h1 := hp e
    have h2 := hp1 e
    have h3 := h e
    by_cases ha : e ∈ a <;> by_cases hb : e ∈ b <;> simp only [mem_inter, mem_union, ha, hb,
      and_true, and_false, or_true, or_false, ite_true, ite_false, and_self, or_self, le_refl]
    linarith

/-- The inequality of Holley without normalisation. -/
theorem sum_mul_sum_le {F f g : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F)
    (hf : ∀ O, 0 ≤ f O) (hg : ∀ O, 0 ≤ g O) (h : ∀ a b, f a * g b ≤ f (a ∩ b) * g (a ∪ b)) :
    (∑ O, F O * f O) * ∑ O, g O ≤ (∑ O, f O) * ∑ O, F O * g O := by
  refine four_functions_theorem_univ (fun O ↦ F O * f O) g f (fun O ↦ F O * g O)
    (fun O ↦ mul_nonneg (hF0 O) (hf O)) hg hf (fun O ↦ mul_nonneg (hF0 O) (hg O)) fun a b ↦ ?_
  have h1 : F a ≤ F (a ∪ b) := hF subset_union_left
  calc F a * f a * g b = F a * (f a * g b) := by ring
    _ ≤ F (a ∪ b) * (f (a ∩ b) * g (a ∪ b)) :=
      mul_le_mul h1 (h a b) (mul_nonneg (hf a) (hg b)) (hF0 _)
    _ = f (a ∩ b) * (F (a ∪ b) * g (a ∪ b)) := by ring

theorem bernoulli_eq (p : E → ℝ) (O : Finset E) :
    bernoulli p O = (∏ e ∈ O, p e) * ∏ e ∈ univ \ O, (1 - p e) := by
  rw [bernoulli, prod_ite, filter_mem_eq_inter, univ_inter]
  congr 1
  refine prod_congr ?_ fun _ _ ↦ rfl
  ext e
  simp

/-- The probabilities of the sets add up to one. -/
theorem sum_bernoulli (p : E → ℝ) : ∑ O, bernoulli p O = 1 := by
  have h1 := (Finset.prod_add p (fun e ↦ 1 - p e) univ).symm
  rw [prod_congr rfl fun e _ ↦ add_sub_cancel (p e) 1, prod_const_one] at h1
  rw [← h1, ← Finset.powerset_univ]
  exact sum_congr rfl fun O _ ↦ bernoulli_eq p O

/-! ### Given values -/

/-- The condition that the open elements of `R` are those of `η`. -/
def valuesOn (R η : Finset E) (O : Finset E) : ℝ := if O ∩ R = η then 1 else 0

omit [Fintype E] in
theorem valuesOn_nonneg (R η O : Finset E) : 0 ≤ valuesOn R η O := by
  unfold valuesOn
  split_ifs <;> norm_num

omit [Fintype E] in
theorem valuesOn_mul_le {R η η' : Finset E} (h : η ⊆ η') (a b : Finset E) :
    valuesOn R η a * valuesOn R η' b ≤ valuesOn R η (a ∩ b) * valuesOn R η' (a ∪ b) := by
  by_cases ha : a ∩ R = η
  · by_cases hb : b ∩ R = η'
    · have h1 : a ∩ b ∩ R = η := by
        rw [inter_inter_distrib_right, ha, hb, inter_eq_left.2 h]
      have h2 : (a ∪ b) ∩ R = η' := by rw [union_inter_distrib_right, ha, hb, union_eq_right.2 h]
      simp only [valuesOn, ha, hb, h1, h2, ite_true, le_refl]
    · simp only [valuesOn, hb, ite_false, mul_zero]
      exact mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg R η' _)
  · simp only [valuesOn, ha, ite_false, zero_mul]
    exact mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg R η' _)

variable (K : Finset E)

/-- **The probabilities `p` in `K` and the values `η` outside `K`.** -/
def outerValues (p : E → ℝ) (η : Finset E) (e : E) : ℝ :=
  if e ∈ K then p e else if e ∈ η then 1 else 0

omit [Fintype E] in
theorem outerValues_nonneg (hp : ∀ e, 0 ≤ p e) (η : Finset E) (e : E) :
    0 ≤ outerValues K p η e := by
  unfold outerValues
  split_ifs
  exacts [hp e, zero_le_one, le_rfl]

omit [Fintype E] in
theorem outerValues_le_one (hp1 : ∀ e, p e ≤ 1) (η : Finset E) (e : E) :
    outerValues K p η e ≤ 1 := by
  unfold outerValues
  split_ifs
  exacts [hp1 e, le_rfl, zero_le_one]

omit [Fintype E] in
theorem outerValues_mono {η η' : Finset E} (h : η ⊆ η') (e : E) :
    outerValues K p η e ≤ outerValues K p η' e := by
  unfold outerValues
  split_ifs with h1 h2 h3 h3
  exacts [le_rfl, le_rfl, absurd (h h2) h3, zero_le_one, le_rfl]

omit [Fintype E] in
theorem outerValues_congr (h : ∀ e ∈ K, p e = p' e) (η : Finset E) :
    outerValues K p η = outerValues K p' η := funext fun e ↦ by
  unfold outerValues
  split_ifs with h1
  exacts [h e h1, rfl, rfl]

end LGT.SpinClusters

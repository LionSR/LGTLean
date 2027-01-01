/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FactorClusters

/-!
# The influence of the other elements on one element

Random clusters with a factor `f` (`LGTLean/Net/FactorClusters.lean`) and one element `e`.

* `LGT.FactorClusters.ratio`: the quotient `f(O ∪ {e}) / f(O)`; it is at most one, and increasing
  in `O`.
* `LGT.FactorClusters.openProb_eq_ratio`: **`e` is open with the probability
  `p m / (p m + 1 - p)`, `p = p_e` and `m` the mean of this quotient if `e` is closed.**
* `LGT.FactorClusters.openProb_sub_le_ratio`: **so this probability changes by at most
  `κ⁻² p (1 - p)` times the change of `m`**, if the quotient is at least `κ`. The factor
  `p (1 - p)` is of the order of the time step for all elements of a quantum model in small time
  steps.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT

namespace FactorClusters

open SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E] {f : ClusterFactor E} {p p' : E → ℝ}

variable (f) in
/-- The quotient of the factors with and without `e`. -/
def ratio (e : E) (O : Finset E) : ℝ := f (insert e O) / f O

omit [Fintype E] in
theorem ratio_nonneg (e : E) (O : Finset E) : 0 ≤ ratio f e O :=
  div_nonneg (f.nonneg _) (f.nonneg _)

omit [Fintype E] in
theorem ratio_le_one (e : E) (O : Finset E) : ratio f e O ≤ 1 :=
  (div_le_one (f.pos _)).2 (f.anti (subset_insert e O))

omit [Fintype E] in
/-- **It is increasing**, by the lattice condition. -/
theorem ratio_mono (e : E) : Monotone (ratio f e) := fun O O' h ↦ by
  by_cases he : e ∈ O'
  · have h1 : ratio f e O' = 1 := by rw [ratio, insert_eq_of_mem he, div_self (f.pos _).ne']
    rw [h1]
    exact ratio_le_one e O
  · have h1 := f.mul_le (insert e O) O'
    have h2 : insert e O ∩ O' = O := by
      rw [insert_inter_of_notMem he, inter_eq_left.2 h]
    have h3 : insert e O ∪ O' = insert e O' := by rw [insert_union, union_eq_right.2 h]
    rw [h2, h3] at h1
    rw [ratio, ratio, div_le_div_iff₀ (f.pos _) (f.pos _)]
    linarith

/-- The sum over the sets with and without `e`. -/
theorem sum_weight_split (e : E) (G : Finset E → ℝ) :
    ∑ O, G O * weight f p O = ∑ O, ((1 - p e) * G O + p e * (G (insert e O) * ratio f e O)) *
      weight f (Function.update p e 0) O := by
  have h3 : ∀ g : Finset E → ℝ, ∑ O, g O = ∑ O with e ∉ O, (g O + g (insert e O)) := fun g ↦ by
    rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ fun O ↦ e ∉ O]
    congr 1
    refine sum_nbij' (fun O ↦ O.erase e) (fun O ↦ insert e O) ?_ ?_ ?_ ?_ ?_
    · intro O _; simp
    · intro O _; simp
    · intro O hO
      exact insert_erase (not_not.1 (mem_filter.1 hO).2)
    · intro O hO
      exact erase_insert (mem_filter.1 hO).2
    · intro O hO
      rw [insert_erase (not_not.1 (mem_filter.1 hO).2)]
  rw [h3, h3]
  refine sum_congr rfl fun O hO ↦ ?_
  have he := (mem_filter.1 hO).2
  set b : ℝ := ∏ i ∈ univ.erase e, if i ∈ O then p i else 1 - p i with hb
  have e1 : bernoulli p O = (1 - p e) * b := by
    rw [bernoulli, ← mul_prod_erase _ _ (mem_univ e), ite_eq_right he]
  have e2 : bernoulli p (insert e O) = p e * b := by
    rw [bernoulli, ← mul_prod_erase _ _ (mem_univ e), ite_eq_left (mem_insert_self e O)]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    simp only [mem_insert, ne_of_mem_erase hi, false_or]
  have e3 : bernoulli (Function.update p e 0) O = b := by
    rw [bernoulli, ← mul_prod_erase _ _ (mem_univ e), ite_eq_right he, Function.update_self,
      sub_zero, one_mul]
    exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  have e4 : bernoulli (Function.update p e 0) (insert e O) = 0 :=
    prod_eq_zero (mem_univ e) (by rw [ite_eq_left (mem_insert_self e O), Function.update_self])
  have h0 := (f.pos O).ne'
  simp only [weight, e1, e2, e3, e4, ratio]
  field_simp
  ring

/-- **The probability that one element is open.** -/
theorem openProb_eq_ratio (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (e : E) :
    openProb f p e = p e * mean f (Function.update p e 0) (ratio f e) /
      (p e * mean f (Function.update p e 0) (ratio f e) + (1 - p e)) := by
  have hq : ∀ i, 0 ≤ Function.update p e 0 i := fun i ↦ by
    by_cases h : i = e
    · subst h; rw [Function.update_self]
    · rw [Function.update_of_ne h]; exact hp i
  have hq1 : ∀ i, Function.update p e 0 i ≤ 1 := fun i ↦ by
    by_cases h : i = e
    · subst h; rw [Function.update_self]; exact zero_le_one
    · rw [Function.update_of_ne h]; exact hp1 i
  have hZ := sum_weight_pos_of_mem (f := f) hq hq1
  set Z := ∑ O, weight f (Function.update p e 0) O with hZ'
  set m := mean f (Function.update p e 0) (ratio f e) with hm
  have hmZ : ∑ O, ratio f e O * weight f (Function.update p e 0) O = m * Z :=
    (mean_mul hq hq1 _).symm
  -- the sets with `e` have the weight zero
  have h0 : ∀ O, e ∈ O → weight f (Function.update p e 0) O = 0 := fun O he ↦ by
    rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul]
    rw [ite_eq_left he, Function.update_self]
  have h1 : ∑ O, (if e ∈ O then 1 else 0) * weight f p O = p e * (m * Z) := by
    rw [sum_weight_split e, ← hmZ, mul_sum]
    refine sum_congr rfl fun O _ ↦ ?_
    by_cases he : e ∈ O
    · rw [h0 O he, mul_zero, mul_zero, mul_zero]
    · rw [ite_eq_right he, ite_eq_left (mem_insert_self e O)]
      ring
  have h2 : ∑ O, weight f p O = (p e * m + (1 - p e)) * Z := by
    have h3 := sum_weight_split (f := f) (p := p) e fun _ ↦ 1
    simp only [one_mul, mul_one, add_mul, sum_add_distrib] at h3
    rw [h3, ← mul_sum]
    have h4 : ∑ O, p e * ratio f e O * weight f (Function.update p e 0) O = p e * (m * Z) := by
      rw [← hmZ, mul_sum]
      exact sum_congr rfl fun O _ ↦ by ring
    rw [h4]
    ring
  rw [openProb, mean, h1, h2, ← mul_assoc, mul_div_mul_right _ _ hZ.ne']

/-- Only the sets with a positive weight matter. -/
theorem mean_congr_support {F F' : Finset E → ℝ} (h : ∀ O, weight f p O ≠ 0 → F O = F' O) :
    mean f p F = mean f p F' := by
  rw [mean, mean]
  congr 1
  refine sum_congr rfl fun O _ ↦ ?_
  by_cases h0 : weight f p O = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h O h0]

/-- **The mean of the quotient with `e` closed** is the inverse of the mean of the inverse quotient
with `e` open. -/
theorem mean_ratio_eq_inv (e : E) : mean f (Function.update p e 0) (ratio f e) =
    (mean f (Function.update p e 1) fun O ↦ (ratio f e (O.erase e))⁻¹)⁻¹ := by
  have h0 := sum_weight_split (f := f) (p := Function.update p e 1) e fun _ ↦ 1
  have h1 := sum_weight_split (f := f) (p := Function.update p e 1) e
    fun O ↦ (ratio f e (O.erase e))⁻¹
  simp only [Function.update_self, Function.update_idem, sub_self, zero_mul, zero_add, one_mul]
    at h0 h1
  have h2 : ∑ O, (ratio f e ((insert e O).erase e))⁻¹ * ratio f e O *
      weight f (Function.update p e 0) O = ∑ O, weight f (Function.update p e 0) O := by
    refine sum_congr rfl fun O _ ↦ ?_
    by_cases he : e ∈ O
    · rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul, mul_zero]
      rw [ite_eq_left he, Function.update_self]
    · rw [erase_insert he, inv_mul_cancel₀, one_mul]
      exact (div_pos (f.pos _) (f.pos _)).ne'
  rw [mean, mean, h0, h1, h2, inv_div]

/-- **The influence of the other elements on one element.** -/
theorem openProb_sub_le_ratio (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {e : E} (he : p e = p' e) {κ : ℝ} (hκ : 0 < κ) (hκf : ∀ O, κ ≤ ratio f e O) :
    openProb f p' e - openProb f p e ≤ κ⁻¹ ^ 2 * (p e * (1 - p e)) *
      (mean f (Function.update p' e 0) (ratio f e) -
        mean f (Function.update p e 0) (ratio f e)) := by
  have hp1' := fun e ↦ (h e).trans (hp1 e)
  have hp' := fun e ↦ (hp e).trans (h e)
  have hq : ∀ {q : E → ℝ}, (∀ i, 0 ≤ q i) → ∀ i, 0 ≤ Function.update q e 0 i := fun {q} hq i ↦ by
    by_cases h : i = e
    · subst h; rw [Function.update_self]
    · rw [Function.update_of_ne h]; exact hq i
  have hq1 : ∀ {q : E → ℝ}, (∀ i, q i ≤ 1) → ∀ i, Function.update q e 0 i ≤ 1 := fun {q} hq i ↦ by
    by_cases h : i = e
    · subst h; rw [Function.update_self]; exact zero_le_one
    · rw [Function.update_of_ne h]; exact hq i
  have hle : ∀ i, Function.update p e 0 i ≤ Function.update p' e 0 i := fun i ↦ by
    by_cases h1 : i = e
    · subst h1; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h1, Function.update_of_ne h1]; exact h i
  rw [openProb_eq_ratio hp hp1', openProb_eq_ratio hp' hp1, ← he]
  set m := mean f (Function.update p e 0) (ratio f e) with hm
  set m' := mean f (Function.update p' e 0) (ratio f e) with hm'
  have h1 : m ≤ m' := mean_le_mean (hq hp) (hq1 hp1) hle (ratio_mono e)
  have h2 : κ ≤ m := (mean_const (f := f) (hq hp) (hq1 hp1') κ).symm.le.trans
    (mean_mono (hq hp) (hq1 hp1') hκf)
  have hκ1 : κ ≤ 1 := (hκf ∅).trans (ratio_le_one e ∅)
  have h3 : ∀ x, κ ≤ x → κ ≤ p e * x + (1 - p e) := fun x hx ↦ by
    have h4 := mul_le_mul_of_nonneg_left hx (hp e)
    have h5 := mul_le_mul_of_nonneg_right hκ1 (sub_nonneg.2 (hp1' e))
    linarith
  have h4 := h3 m h2
  have h5 := h3 m' (h2.trans h1)
  have h6 : p e * m' / (p e * m' + (1 - p e)) - p e * m / (p e * m + (1 - p e)) =
      p e * (1 - p e) * (m' - m) / ((p e * m' + (1 - p e)) * (p e * m + (1 - p e))) := by
    rw [div_sub_div _ _ (hκ.trans_le h5).ne' (hκ.trans_le h4).ne']
    congr 1
    ring
  have h7 : 0 ≤ p e * (1 - p e) * (m' - m) :=
    mul_nonneg (mul_nonneg (hp e) (sub_nonneg.2 (hp1' e))) (sub_nonneg.2 h1)
  rw [h6]
  calc _ ≤ p e * (1 - p e) * (m' - m) / (κ * κ) :=
        div_le_div_of_nonneg_left h7 (mul_pos hκ hκ) (mul_le_mul h5 h4 hκ.le (hκ.le.trans h5))
    _ = _ := by field_simp

end FactorClusters

end LGT

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BernoulliSets
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Random clusters with a factor that satisfies the lattice condition

The weight of a finite set `O` of open elements is `Π_{e ∈ O} p_e Π_{e ∉ O} (1 - p_e) · f(O)`, with
a positive decreasing function `f` that satisfies `f(O) f(O') ≤ f(O ∩ O') f(O ∪ O')`
(`LGT.ClusterFactor`). Examples are `2^{-rk O}` for spins `±1`
(`LGTLean/Net/SpinClusters.lean`) and the number of the configurations with values in a finite
abelian group that satisfy the constraints of the open elements
(`LGTLean/Net/GroupClusters.lean`).

* `LGT.FactorClusters.holley`, `LGT.FactorClusters.mean_le_mean`: comparison for `p ≤ p'`.
* `LGT.FactorClusters.sum_mul_le_of_values`, `LGT.FactorClusters.sum_mul_le_independent`,
  `LGT.FactorClusters.sum_closed_mul_le`: conditional laws; domination by independent elements; the
  law with some elements closed is the smallest.
* `LGT.FactorClusters.mean_le_product`: domination by a product law.
* `LGT.FactorClusters.mean_eq_outer`: the mean is the mean of the conditional means.
* `LGT.FactorClusters.mean_sub_mean_le`: comparison through one shell.

The proofs are described in `LGTLean/Net/{SpinClusters,ShellComparison,ProductDomination}.lean`,
where these are the theorems for spins `±1`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT

/-- **A factor for random clusters**: positive, decreasing, and with the lattice condition. -/
structure ClusterFactor (E : Type*) [DecidableEq E] where
  /-- The function of the open elements. -/
  toFun : Finset E → ℝ
  pos : ∀ O, 0 < toFun O
  anti : ∀ {O O'}, O ⊆ O' → toFun O' ≤ toFun O
  mul_le : ∀ O O', toFun O * toFun O' ≤ toFun (O ∩ O') * toFun (O ∪ O')

namespace ClusterFactor

variable {E : Type*} [DecidableEq E]

instance : CoeFun (ClusterFactor E) fun _ ↦ Finset E → ℝ := ⟨toFun⟩

theorem nonneg (f : ClusterFactor E) (O : Finset E) : 0 ≤ f O := (f.pos O).le

end ClusterFactor

namespace FactorClusters

open SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E]

variable (f : ClusterFactor E) (p : E → ℝ)

/-- **The weight of a set of open elements.** -/
def weight (O : Finset E) : ℝ := bernoulli p O * f O

variable {f p} {p' q : E → ℝ}

/-! ### The comparison -/

theorem weight_nonneg (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (O : Finset E) :
    0 ≤ weight f p O := mul_nonneg (bernoulli_nonneg hp hp1 O) (f.nonneg O)

/-- **The lattice condition**, for two sets of probabilities. -/
theorem weight_mul_weight_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (a b : Finset E) :
    weight f p a * weight f p' b ≤ weight f p (a ∩ b) * weight f p' (a ∪ b) := by
  have h1 := bernoulli_mul_le hp hp1 h a b
  have h2 := f.mul_le a b
  have h3 : 0 ≤ bernoulli p (a ∩ b) * bernoulli p' (a ∪ b) :=
    mul_nonneg (bernoulli_nonneg hp (fun e ↦ (h e).trans (hp1 e)) _)
      (bernoulli_nonneg (fun e ↦ (hp e).trans (h e)) hp1 _)
  have h4 := mul_le_mul h1 h2 (mul_nonneg (f.nonneg _) (f.nonneg _)) h3
  simp only [weight]
  linarith

/-- **Comparison of random clusters** with the factors `A`, `B`. -/
theorem holley {F A B : Finset E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1)
    (h : ∀ e, p e ≤ p' e) (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F) (hA : ∀ O, 0 ≤ A O)
    (hB : ∀ O, 0 ≤ B O) (hAB : ∀ a b, A a * B b ≤ A (a ∩ b) * B (a ∪ b)) :
    (∑ O, F O * (A O * weight f p O)) * ∑ O, B O * weight f p' O ≤
      (∑ O, A O * weight f p O) * ∑ O, F O * (B O * weight f p' O) := by
  have hw := weight_nonneg (f := f) hp fun e ↦ (h e).trans (hp1 e)
  have hw' := weight_nonneg (f := f) (fun e ↦ (hp e).trans (h e)) hp1
  refine sum_mul_sum_le hF0 hF (fun O ↦ mul_nonneg (hA O) (hw O))
    (fun O ↦ mul_nonneg (hB O) (hw' O)) fun a b ↦ ?_
  calc _ = (A a * B b) * (weight f p a * weight f p' b) := by ring
    _ ≤ (A (a ∩ b) * B (a ∪ b)) * (weight f p (a ∩ b) * weight f p' (a ∪ b)) :=
      mul_le_mul (hAB a b) (weight_mul_weight_le hp hp1 h a b) (mul_nonneg (hw a) (hw' b))
        (mul_nonneg (hA _) (hB _))
    _ = _ := by ring

/-- **Conditional laws increase in the revealed values.** `N` is a decreasing condition. -/
theorem sum_mul_le_of_values (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {R η η' : Finset E} (hη : η ⊆ η') {F N : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F)
    (hN0 : ∀ O, 0 ≤ N O) (hN : Antitone N) :
    (∑ O, F O * (valuesOn R η O * N O * weight f p O)) * ∑ O, valuesOn R η' O * weight f p' O ≤
      (∑ O, valuesOn R η O * N O * weight f p O) *
        ∑ O, F O * (valuesOn R η' O * weight f p' O) := by
  refine holley hp hp1 h hF0 hF (fun O ↦ mul_nonneg (valuesOn_nonneg R η O) (hN0 O))
    (valuesOn_nonneg R η') fun a b ↦ ?_
  calc _ = N a * (valuesOn R η a * valuesOn R η' b) := by ring
    _ ≤ N (a ∩ b) * (valuesOn R η (a ∩ b) * valuesOn R η' (a ∪ b)) :=
      mul_le_mul (hN inter_subset_left) (valuesOn_mul_le hη a b)
        (mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg R η' _)) (hN0 _)
    _ = _ := by ring

/-- **(B1) Domination by independent elements.** Given the values `η` on `R` and any decreasing
condition `N`, the mean of an increasing function `F` is at most that for independent elements
with the same values on `R ∩ K`, where the elements outside `K` are all open. For a function of the
elements of `K` this is the mean for independent elements in `K`. -/
theorem sum_mul_le_independent (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (K : Finset E)
    {R η : Finset E} {F N : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F)
    (hN0 : ∀ O, 0 ≤ N O) (hN : Antitone N) :
    (∑ O, F O * (valuesOn R η O * N O * weight f p O)) *
        ∑ O, valuesOn (R ∩ K) (η ∩ K) O * bernoulli (fun e ↦ if e ∈ K then p e else 1) O ≤
      (∑ O, valuesOn R η O * N O * weight f p O) *
        ∑ O, F O * (valuesOn (R ∩ K) (η ∩ K) O *
          bernoulli (fun e ↦ if e ∈ K then p e else 1) O) := by
  set q : E → ℝ := fun e ↦ if e ∈ K then p e else 1 with hq
  have hpq : ∀ e, p e ≤ q e := fun e ↦ by
    rw [hq]
    dsimp only
    split_ifs
    exacts [le_rfl, hp1 e]
  have hq1 : ∀ e, q e ≤ 1 := fun e ↦ by
    rw [hq]
    dsimp only
    split_ifs
    exacts [hp1 e, le_rfl]
  have hw := weight_nonneg (f := f) hp hp1
  have hb := bernoulli_nonneg (fun e ↦ (hp e).trans (hpq e)) hq1
  refine sum_mul_sum_le hF0 hF
    (fun O ↦ mul_nonneg (mul_nonneg (valuesOn_nonneg R η O) (hN0 O)) (hw O))
    (fun O ↦ mul_nonneg (valuesOn_nonneg _ _ O) (hb O)) fun a b ↦ ?_
  have h1 : weight f p a * bernoulli q b ≤ weight f p (a ∩ b) * bernoulli q (a ∪ b) := by
    have h2 := bernoulli_mul_le hp hq1 hpq a b
    have h3 : f a ≤ f (a ∩ b) :=
      f.anti inter_subset_left
    have h4 := mul_le_mul h2 h3 (f.nonneg _) (mul_nonneg (bernoulli_nonneg hp hp1 _) (hb _))
    simp only [weight]
    linarith
  by_cases hzero : bernoulli q b = 0
  · rw [hzero, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (valuesOn_nonneg _ _ _) (hN0 _)) (hw _))
      (mul_nonneg (valuesOn_nonneg _ _ _) (hb _))
  · -- all elements outside `K` are open in `b`
    have hKb : ∀ e, e ∉ K → e ∈ b := fun e he ↦ by
      by_contra heb
      refine hzero (prod_eq_zero (mem_univ e) ?_)
      rw [ite_eq_right heb, hq]
      dsimp only
      rw [ite_eq_right he, sub_self]
    have h2 : valuesOn R η a * valuesOn (R ∩ K) (η ∩ K) b ≤
        valuesOn R η (a ∩ b) * valuesOn (R ∩ K) (η ∩ K) (a ∪ b) := by
      by_cases ha : a ∩ R = η
      · by_cases hbK : b ∩ (R ∩ K) = η ∩ K
        · have h3 : a ∩ b ∩ R = η := by
            rw [← ha]
            ext e
            simp only [mem_inter]
            constructor
            · rintro ⟨⟨h4, -⟩, h5⟩
              exact ⟨h4, h5⟩
            · rintro ⟨h4, h5⟩
              refine ⟨⟨h4, ?_⟩, h5⟩
              by_cases heK : e ∈ K
              · have h6 : e ∈ η ∩ K := mem_inter.2 ⟨ha ▸ mem_inter.2 ⟨h4, h5⟩, heK⟩
                rw [← hbK] at h6
                exact (mem_inter.1 h6).1
              · exact hKb e heK
          have h4 : (a ∪ b) ∩ (R ∩ K) = η ∩ K := by
            rw [union_inter_distrib_right, hbK, ← inter_assoc, ha, union_self]
          simp only [valuesOn, ha, hbK, h3, h4, ite_true, le_refl]
        · simp only [valuesOn, hbK, ite_false, mul_zero]
          exact mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg _ _ _)
      · simp only [valuesOn, ha, ite_false, zero_mul]
        exact mul_nonneg (valuesOn_nonneg R η _) (valuesOn_nonneg _ _ _)
    calc _ = N a * ((valuesOn R η a * valuesOn (R ∩ K) (η ∩ K) b) *
          (weight f p a * bernoulli q b)) := by ring
      _ ≤ N (a ∩ b) * ((valuesOn R η (a ∩ b) * valuesOn (R ∩ K) (η ∩ K) (a ∪ b)) *
          (weight f p (a ∩ b) * bernoulli q (a ∪ b))) :=
        mul_le_mul (hN inter_subset_left) (mul_le_mul h2 h1 (mul_nonneg (hw _) (hb _))
          (mul_nonneg (valuesOn_nonneg _ _ _) (valuesOn_nonneg _ _ _)))
          (mul_nonneg (mul_nonneg (valuesOn_nonneg _ _ _) (valuesOn_nonneg _ _ _))
            (mul_nonneg (hw _) (hb _))) (hN0 _)
      _ = _ := by ring

/-- **(B2) The law with the elements of `K` closed is the smallest.** `N` is any condition on the
elements of `K`, for instance their values; `R` is a set of revealed elements outside `K`, with
fewer open ones on the left side. -/
theorem sum_closed_mul_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (K : Finset E)
    {R η η' : Finset E} (hη : η ⊆ η') {F N : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F)
    (hN0 : ∀ O, 0 ≤ N O) (hN : ∀ O O', O ∩ K = O' ∩ K → N O = N O') :
    (∑ O, F O * (valuesOn R η O * weight f (fun e ↦ if e ∈ K then 0 else p e) O)) *
        ∑ O, valuesOn R η' O * N O * weight f p O ≤
      (∑ O, valuesOn R η O * weight f (fun e ↦ if e ∈ K then 0 else p e) O) *
        ∑ O, F O * (valuesOn R η' O * N O * weight f p O) := by
  set q : E → ℝ := fun e ↦ if e ∈ K then 0 else p e with hq
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ by
    rw [hq]
    dsimp only
    split_ifs
    exacts [le_rfl, hp e]
  have hqp : ∀ e, q e ≤ p e := fun e ↦ by
    rw [hq]
    dsimp only
    split_ifs
    exacts [hp e, le_rfl]
  have hw := weight_nonneg (f := f) hp hp1
  have hw' := weight_nonneg (f := f) hq0 fun e ↦ (hqp e).trans (hp1 e)
  refine sum_mul_sum_le hF0 hF (fun O ↦ mul_nonneg (valuesOn_nonneg R η O) (hw' O))
    (fun O ↦ mul_nonneg (mul_nonneg (valuesOn_nonneg R η' O) (hN0 O)) (hw O)) fun a b ↦ ?_
  by_cases hzero : weight f q a = 0
  · rw [hzero, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (valuesOn_nonneg _ _ _) (hw' _))
      (mul_nonneg (mul_nonneg (valuesOn_nonneg _ _ _) (hN0 _)) (hw _))
  · -- no element of `K` is open in `a`
    have hKa : ∀ e ∈ K, e ∉ a := fun e he hea ↦ by
      refine hzero ?_
      rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul]
      rw [ite_eq_left hea, hq]
      dsimp only
      rw [ite_eq_left he]
    have h1 : N (a ∪ b) = N b := hN _ _ (by
      ext e
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h2 | h2, h3⟩
        · exact (hKa e h3 h2).elim
        · exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩
        exact ⟨.inr h2, h3⟩)
    calc _ = N b * ((valuesOn R η a * valuesOn R η' b) * (weight f q a * weight f p b)) := by ring
      _ ≤ N b * ((valuesOn R η (a ∩ b) * valuesOn R η' (a ∪ b)) *
          (weight f q (a ∩ b) * weight f p (a ∪ b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (valuesOn_mul_le hη a b)
          (weight_mul_weight_le hq0 hp1 hqp a b) (mul_nonneg (hw' _) (hw _))
          (mul_nonneg (valuesOn_nonneg _ _ _) (valuesOn_nonneg _ _ _))) (hN0 _)
      _ = _ := by
        rw [h1]
        ring

/-! ### Means -/

/-- The sum of the weights is positive. -/
theorem sum_weight_pos_of_mem (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    0 < ∑ O, weight f p O := by
  have h1 : f univ ≤ ∑ O, weight f p O := by
    calc f univ = ∑ O, bernoulli p O * f univ := by rw [← sum_mul, sum_bernoulli, one_mul]
      _ ≤ _ := sum_le_sum fun O _ ↦ mul_le_mul_of_nonneg_left (f.anti (subset_univ O))
        (bernoulli_nonneg hp hp1 O)
  exact (f.pos _).trans_le h1

variable (f) in
/-- **The mean of a function of the open elements.** -/
def mean (p : E → ℝ) (F : Finset E → ℝ) : ℝ := (∑ O, F O * weight f p O) / ∑ O, weight f p O

theorem mean_mul (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (F : Finset E → ℝ) :
    mean f p F * ∑ O, weight f p O = ∑ O, F O * weight f p O :=
  div_mul_cancel₀ _ (sum_weight_pos_of_mem hp hp1).ne'

theorem mean_const (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (c : ℝ) :
    mean f p (fun _ ↦ c) = c := by
  rw [mean, ← mul_sum, mul_div_cancel_right₀ _ (sum_weight_pos_of_mem hp hp1).ne']

theorem mean_add (F G : Finset E → ℝ) :
    mean f p (fun O ↦ F O + G O) = mean f p F + mean f p G := by
  simp only [mean, add_mul, sum_add_distrib, add_div]

theorem mean_const_mul (c : ℝ) (F : Finset E → ℝ) :
    mean f p (fun O ↦ c * F O) = c * mean f p F := by
  simp only [mean, mul_assoc, ← mul_sum, mul_div_assoc]

theorem mean_sum {ι : Type*} (Q : Finset ι) (F : ι → Finset E → ℝ) :
    mean f p (fun O ↦ ∑ i ∈ Q, F i O) = ∑ i ∈ Q, mean f p (F i) := by
  simp only [mean, sum_mul]
  rw [sum_comm, sum_div]

theorem mean_mono (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {F G : Finset E → ℝ}
    (h : ∀ O, F O ≤ G O) : mean f p F ≤ mean f p G :=
  div_le_div_of_nonneg_right (sum_le_sum fun O _ ↦
    mul_le_mul_of_nonneg_right (h O) (weight_nonneg hp hp1 O)) (sum_weight_pos_of_mem hp hp1).le

/-- **The mean of an increasing function increases in the probabilities.** -/
theorem mean_le_mean (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {F : Finset E → ℝ} (hF : Monotone F) : mean f p F ≤ mean f p' F := by
  have hp1' := fun e ↦ (h e).trans (hp1 e)
  have hp' := fun e ↦ (hp e).trans (h e)
  -- subtract the smallest value
  have h1 : mean f p (fun O ↦ F O - F ∅) ≤ mean f p' fun O ↦ F O - F ∅ := by
    have h2 := holley (f := f) (F := fun O ↦ F O - F ∅) (A := fun _ ↦ 1) (B := fun _ ↦ 1) hp hp1 h
      (fun O ↦ sub_nonneg.2 (hF (empty_subset O))) (fun O O' hO ↦ sub_le_sub_right (hF hO) _)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) fun _ _ ↦ le_rfl
    simp only [one_mul] at h2
    rw [mean, mean, div_le_div_iff₀ (sum_weight_pos_of_mem hp hp1') (sum_weight_pos_of_mem hp' hp1)]
    linarith
  have h2 : ∀ {q : E → ℝ}, (∀ e, 0 ≤ q e) → (∀ e, q e ≤ 1) →
      mean f q (fun O ↦ F O - F ∅) = mean f q F - F ∅ := fun {q} hq hq1 ↦ by
    have h3 := mean_add (f := f) (p := q) F fun _ ↦ -F ∅
    rw [mean_const hq hq1] at h3
    simpa only [← sub_eq_add_neg] using h3
  rw [h2 hp hp1', h2 hp' hp1] at h1
  linarith

/-! ### Given values outside a set -/

variable (K : Finset E)

/-- The weight for given values outside `K`. -/
theorem weight_eq_outer (O : Finset E) : weight f p O =
    (∏ e ∈ Kᶜ, if e ∈ O then p e else 1 - p e) * weight f (outerValues K p (O \ K)) O := by
  rw [weight, weight, ← mul_assoc]
  congr 1
  rw [bernoulli, bernoulli, ← prod_mul_prod_compl K, ← prod_mul_prod_compl K, mul_comm]
  have h1 : ∏ e ∈ Kᶜ, (if e ∈ O then outerValues K p (O \ K) e else
      1 - outerValues K p (O \ K) e) = 1 := prod_eq_one fun e he ↦ by
    have he' : e ∉ K := mem_compl.1 he
    by_cases h2 : e ∈ O <;> simp [outerValues, he', h2]
  rw [h1, mul_one]
  congr 1
  exact prod_congr rfl fun e he ↦ by simp only [outerValues, he, ite_true]

theorem weight_outer_eq_zero {O η : Finset E} (hη : Disjoint η K) (h : O \ K ≠ η) :
    weight f (outerValues K p η) O = 0 := by
  obtain ⟨e, he⟩ : ∃ e, ¬(e ∈ O \ K ↔ e ∈ η) := by
    by_contra h1
    push Not at h1
    exact h (Finset.ext h1)
  have heK : e ∉ K := fun h1 ↦ he ⟨fun h2 ↦ absurd h1 (mem_sdiff.1 h2).2,
    fun h2 ↦ absurd h1 (disjoint_left.1 hη h2)⟩
  rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul]
  by_cases h2 : e ∈ O <;> by_cases h3 : e ∈ η <;> simp [outerValues, heK, h2, h3] at he ⊢

/-- **The mean is the mean of the conditional means** given the values outside `K`. -/
theorem sum_mul_weight_eq_outer (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (F : Finset E → ℝ) :
    ∑ O, F O * weight f p O =
      ∑ O, mean f (outerValues K p (O \ K)) F * weight f p O := by
  have h1 : ∀ (η : Finset E), Disjoint η K → ∀ F : Finset E → ℝ,
      ∑ O with O \ K = η, F O * weight f p O =
        (∏ e ∈ Kᶜ, if e ∈ η then p e else 1 - p e) *
          ∑ O, F O * weight f (outerValues K p η) O := fun η hη F ↦ by
    rw [← sum_filter_add_sum_filter_not univ (fun O ↦ O \ K = η) fun O ↦
      F O * weight f (outerValues K p η) O, sum_eq_zero (s := univ.filter fun O ↦ ¬O \ K = η)
        fun O hO ↦ by rw [weight_outer_eq_zero K hη (mem_filter.1 hO).2, mul_zero], add_zero,
      mul_sum]
    refine sum_congr rfl fun O hO ↦ ?_
    have h2 := (mem_filter.1 hO).2
    rw [weight_eq_outer K, h2, prod_congr rfl (g := fun e ↦ if e ∈ η then p e else 1 - p e)
      fun e he ↦ by
        have h3 : e ∈ O ↔ e ∈ η := by
          rw [← h2, mem_sdiff]
          exact ⟨fun h ↦ ⟨h, mem_compl.1 he⟩, fun h ↦ h.1⟩
        simp only [h3]]
    ring
  rw [← sum_fiberwise univ (fun O ↦ O \ K) fun O ↦ F O * weight f p O,
    ← sum_fiberwise univ (fun O ↦ O \ K) fun O ↦
      mean f (outerValues K p (O \ K)) F * weight f p O]
  refine sum_congr rfl fun η _ ↦ ?_
  by_cases hη : Disjoint η K
  · have h2 : ∑ O with O \ K = η, mean f (outerValues K p (O \ K)) F * weight f p O =
        ∑ O with O \ K = η, mean f (outerValues K p η) F * weight f p O :=
      sum_congr rfl fun O hO ↦ by rw [(mem_filter.1 hO).2]
    rw [h1 η hη, h2, h1 η hη fun _ ↦ mean f (outerValues K p η) F, ← mul_sum,
      mean_mul (outerValues_nonneg K hp η) (outerValues_le_one K hp1 η)]
  · have h2 : univ.filter (fun O : Finset E ↦ O \ K = η) = ∅ :=
      filter_eq_empty_iff.2 fun O _ h ↦ hη (h ▸ sdiff_disjoint)
    rw [h2, sum_empty, sum_empty]

theorem mean_eq_outer (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (F : Finset E → ℝ) :
    mean f p F = mean f p fun O ↦ mean f (outerValues K p (O \ K)) F := by
  rw [mean, sum_mul_weight_eq_outer K hp hp1]
  rfl

/-! ### What the elements in a set see of the others -/

/-- The sum over the open elements in `K`, if the elements outside are given. -/
theorem sum_outerValues (G : Finset E → ℝ) (η : Finset E) :
    ∑ O, G O * weight f (outerValues K p η) O = ∑ A ∈ K.powerset,
      G (A ∪ η \ K) * ((∏ e ∈ K, if e ∈ A then p e else 1 - p e) * f (A ∪ η \ K)) := by
  have hη : outerValues K p η = outerValues K p (η \ K) := funext fun e ↦ by
    unfold outerValues
    split_ifs with h1 h2 h3 h3
    exacts [rfl, rfl, absurd (mem_sdiff.2 ⟨h2, h1⟩) h3, absurd (mem_sdiff.1 h3).1 h2, rfl]
  have hd : Disjoint (η \ K) K := sdiff_disjoint
  have hinj : Set.InjOn (fun A ↦ A ∪ η \ K) (K.powerset : Set (Finset E)) := fun A hA A' hA' h ↦ by
    have h1 : ∀ A ⊆ K, (A ∪ η \ K) ∩ K = A := fun A hA ↦ by
      rw [union_inter_distrib_right, inter_eq_left.2 hA, disjoint_iff_inter_eq_empty.1 hd,
        union_empty]
    rw [← h1 A (mem_powerset.1 hA), ← h1 A' (mem_powerset.1 hA')]
    exact congrArg (· ∩ K) h
  rw [hη, ← sum_subset (subset_univ (K.powerset.image fun A ↦ A ∪ η \ K)) fun O _ hO ↦ ?_,
    sum_image hinj]
  · refine sum_congr rfl fun A hA ↦ ?_
    have hA := mem_powerset.1 hA
    rw [weight, bernoulli, ← prod_mul_prod_compl K]
    have h1 : ∏ e ∈ Kᶜ, (if e ∈ A ∪ η \ K then outerValues K p (η \ K) e else
        1 - outerValues K p (η \ K) e) = 1 := prod_eq_one fun e he ↦ by
      have he : e ∉ K := mem_compl.1 he
      have heA : e ∉ A := fun h ↦ he (hA h)
      by_cases h2 : e ∈ η <;> simp [outerValues, he, heA, h2]
    have h2 : ∏ e ∈ K, (if e ∈ A ∪ η \ K then outerValues K p (η \ K) e else
        1 - outerValues K p (η \ K) e) = ∏ e ∈ K, if e ∈ A then p e else 1 - p e :=
      prod_congr rfl fun e he ↦ by simp [outerValues, he]
    rw [h1, h2, mul_one]
  · rw [weight_outer_eq_zero K hd fun h ↦ hO (mem_image.2 ⟨O ∩ K,
      mem_powerset.2 inter_subset_right, ?_⟩), mul_zero]
    rw [← h, union_comm]
    exact sdiff_union_inter O K

/-- **When the conditional means are the same**: for the given elements `η` and `η'` outside `K` the
factors differ by a constant. -/
theorem mean_outerValues_congr {F : Finset E → ℝ} (hF : ∀ O O', O ∩ K = O' ∩ K → F O = F O')
    {η η' : Finset E} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ A ⊆ K, f (A ∪ η \ K) = c * f (A ∪ η' \ K)) :
    mean f (outerValues K p η) F = mean f (outerValues K p η') F := by
  have key : ∀ G : Finset E → ℝ, (∀ O O', O ∩ K = O' ∩ K → G O = G O') →
      ∑ O, G O * weight f (outerValues K p η) O =
        c * ∑ O, G O * weight f (outerValues K p η') O := fun G hG ↦ by
    rw [sum_outerValues, sum_outerValues, mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    have h3 : G (A ∪ η \ K) = G (A ∪ η' \ K) := hG _ _ (by
      rw [union_inter_distrib_right, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.1 sdiff_disjoint, disjoint_iff_inter_eq_empty.1 sdiff_disjoint])
    rw [h A (mem_powerset.1 hA), h3]
    ring
  have h1 := key (fun _ ↦ 1) fun _ _ _ ↦ rfl
  simp only [one_mul] at h1
  rw [mean, mean, key F hF, h1, mul_div_mul_left _ _ hc]

/-! ### The comparison through a shell -/

/-- The probability that an element is open. -/
def openProb (f : ClusterFactor E) (p : E → ℝ) (i : E) : ℝ :=
  mean f p fun O ↦ if i ∈ O then 1 else 0

/-- **Functions of the elements of `Q`.** If `0 ≤ H ≤ 1` depends on `O ∩ Q` only, then
`|O ∩ Q| - H(O)` is increasing. -/
theorem sum_shell_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {Q : Finset E} {H : Finset E → ℝ} (hH0 : ∀ O, 0 ≤ H O) (hH1 : ∀ O, H O ≤ 1)
    (hHQ : ∀ O O', O ∩ Q = O' ∩ Q → H O = H O') :
    mean f p' H - mean f p H ≤ ∑ i ∈ Q, (openProb f p' i - openProb f p i) := by
  have hcard : ∀ O : Finset E, ∑ i ∈ Q, (if i ∈ O then 1 else 0 : ℝ) = ((O ∩ Q).card : ℝ) :=
    fun O ↦ by rw [sum_ite_mem, sum_const, inter_comm, nsmul_eq_mul, mul_one]
  have hmono : Monotone fun O : Finset E ↦ ∑ i ∈ Q, (if i ∈ O then 1 else 0 : ℝ) + -1 * H O := by
    intro O O' hO
    beta_reduce
    rw [hcard, hcard]
    by_cases h1 : O ∩ Q = O' ∩ Q
    · rw [h1, hHQ O O' h1]
    · have h2 : (O ∩ Q).card < (O' ∩ Q).card :=
        card_lt_card ((inter_subset_inter_right hO).ssubset_of_ne h1)
      have h3 : ((O ∩ Q).card : ℝ) + 1 ≤ (O' ∩ Q).card := by exact_mod_cast h2
      linarith [hH0 O, hH1 O']
  have h1 := mean_le_mean (f := f) hp hp1 h hmono
  rw [mean_add, mean_add, mean_sum, mean_sum, mean_const_mul, mean_const_mul] at h1
  rw [sum_sub_distrib]
  simp only [openProb]
  linarith

open scoped Classical in
/-- **The comparison through a shell.** See the module docstring. -/
theorem mean_sub_mean_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (hK : ∀ e ∈ K, p e = p' e) {F : Finset E → ℝ} {c ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlow : ∀ η, c ≤ mean f (outerValues K p η) F)
    (hupp : ∀ η, mean f (outerValues K p η) F ≤ c + ℓ)
    {Q : Finset E} (hQK : Disjoint Q K) {good : Set (Finset E)}
    (hgood : ∀ η η', η ∩ Q ∈ good → η ∩ Q = η' ∩ Q →
      mean f (outerValues K p η) F = mean f (outerValues K p η') F) :
    mean f p' F - mean f p F ≤ ℓ * (∑ i ∈ Q, (openProb f p' i - openProb f p i) +
      mean f p' fun O ↦ if O ∩ Q ∈ good then 0 else 1) := by
  have hp1' := fun e ↦ (h e).trans (hp1 e)
  have hp' := fun e ↦ (hp e).trans (h e)
  set X : Finset E → ℝ := fun η ↦ mean f (outerValues K p η) F with hX
  have hQ : ∀ O : Finset E, (O \ K) ∩ Q = O ∩ Q := fun O ↦ by
    ext e
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h1 ↦ ⟨h1.1.1, h1.2⟩, fun h1 ↦ ⟨⟨h1.1, disjoint_left.1 hQK h1.2⟩, h1.2⟩⟩
  have e1 : mean f p F = mean f p fun O ↦ X (O \ K) := mean_eq_outer K hp hp1' F
  have e2 : mean f p' F = mean f p' fun O ↦ X (O \ K) := by
    rw [mean_eq_outer K hp' hp1 F]
    simp only [hX, outerValues_congr K hK]
  rcases hℓ.eq_or_lt with hℓ0 | hℓ0
  · have h1 : ∀ η, X η = c := fun η ↦
      le_antisymm (by have := hupp η; rw [← hℓ0, add_zero] at this; exact this) (hlow η)
    rw [e1, e2]
    simp only [h1]
    rw [mean_const hp hp1', mean_const hp' hp1, ← hℓ0, sub_self, zero_mul]
  -- the part of `X` that depends on `Q`
  set G : Finset E → ℝ := fun O ↦ (X (O \ K) - c) / ℓ with hG
  have hG0 : ∀ O, 0 ≤ G O := fun O ↦ div_nonneg (sub_nonneg.2 (hlow _)) hℓ
  have hG1 : ∀ O, G O ≤ 1 := fun O ↦ (div_le_one hℓ0).2 (by linarith [hupp (O \ K)])
  set H : Finset E → ℝ := fun O ↦ if O ∩ Q ∈ good then G O else 0 with hH
  have hHQ : ∀ O O', O ∩ Q = O' ∩ Q → H O = H O' := fun O O' hO ↦ by
    simp only [hH, hO]
    split_ifs with h1
    · have h2 := hgood (O \ K) (O' \ K) (by rw [hQ, hO]; exact h1) (by rw [hQ, hQ, hO])
      simp only [hG, hX, h2]
    · rfl
  have h1 := sum_shell_le (f := f) hp hp1 h (Q := Q) (H := H)
    (fun O ↦ by simp only [hH]; split_ifs; exacts [hG0 O, le_rfl])
    (fun O ↦ by simp only [hH]; split_ifs; exacts [hG1 O, zero_le_one]) hHQ
  have h2 : mean f p H ≤ mean f p G := mean_mono hp hp1' fun O ↦ by
    simp only [hH]; split_ifs; exacts [le_rfl, hG0 O]
  have h3 : mean f p' G ≤ mean f p' H + mean f p' fun O ↦ if O ∩ Q ∈ good then 0 else 1 := by
    rw [← mean_add]
    refine mean_mono hp' hp1 fun O ↦ ?_
    simp only [hH]
    split_ifs
    · rw [add_zero]
    · rw [zero_add]; exact hG1 O
  have h4 : ∀ {q : E → ℝ}, (∀ e, 0 ≤ q e) → (∀ e, q e ≤ 1) →
      mean f q (fun O ↦ X (O \ K)) = c + ℓ * mean f q G := fun {q} hq hq1 ↦ by
    have h5 := mean_add (f := f) (p := q) (fun _ ↦ c) fun O ↦ ℓ * G O
    rw [mean_const hq hq1, mean_const_mul] at h5
    rw [← h5]
    refine congrArg _ (funext fun O ↦ ?_)
    simp only [hG]
    field_simp
    ring
  rw [e1, e2, h4 hp hp1', h4 hp' hp1]
  have h5 : ℓ * (mean f p' G - mean f p G) ≤ ℓ * (∑ i ∈ Q, (openProb f p' i - openProb f p i) +
      mean f p' fun O ↦ if O ∩ Q ∈ good then 0 else 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hℓ
  linarith

/-! ### Domination by a product law -/

/-- The random clusters are dominated by independent elements. -/
theorem mean_le_sum_bernoulli (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {F : Finset E → ℝ}
    (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F) : mean f p F ≤ ∑ O, bernoulli p O * F O := by
  have hw := weight_nonneg (f := f) hp hp1
  have hb := bernoulli_nonneg hp hp1
  have h1 := sum_mul_sum_le hF0 hF hw hb fun a b ↦ by
    have h2 := bernoulli_mul_le hp hp1 (fun _ ↦ le_rfl) a b
    have h3 : f a ≤ f (a ∩ b) :=
      f.anti inter_subset_left
    have h4 := mul_le_mul h2 h3 (f.nonneg _) (mul_nonneg (hb _) (hb _))
    simp only [weight]
    linarith
  rw [sum_bernoulli, mul_one] at h1
  rw [mean, div_le_iff₀ (sum_weight_pos_of_mem hp hp1), mul_comm (∑ O, _)]
  simpa only [mul_comm (bernoulli p _)] using h1

/-- **Domination by a product law.** See the module docstring. -/
theorem mean_le_product (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (K : Finset E)
    (hq : ∀ e, 0 ≤ q e) (hqK : ∀ e ∈ K, q e = 0) (hqp : ∀ e, q e ≤ p e)
    {F : Finset E → Finset E → ℝ} (hF0 : ∀ A B, 0 ≤ F A B)
    (hF₁ : ∀ B, Monotone fun A ↦ F A B) (hF₂ : ∀ A, Antitone (F A)) :
    mean f p (fun O ↦ F (O ∩ K) (O \ K)) ≤
      ∑ A, bernoulli p A * mean f q fun B ↦ F (A ∩ K) (B \ K) := by
  have hq1 := fun e ↦ (hqp e).trans (hp1 e)
  set G : Finset E → ℝ := fun A ↦ mean f q fun B ↦ F (A ∩ K) (B \ K) with hG
  have hG0 : ∀ A, 0 ≤ G A := fun A ↦
    (mean_const (f := f) hq hq1 0).symm.le.trans (mean_mono hq hq1 fun O ↦ hF0 _ _)
  have hGm : Monotone G := fun A A' h ↦
    mean_mono hq hq1 fun O ↦ hF₁ _ (inter_subset_inter_right h)
  refine le_trans ?_ (mean_le_sum_bernoulli (f := f) hp hp1 hG0 hGm)
  rw [mean_eq_outer Kᶜ hp hp1]
  refine mean_mono hp hp1 fun O ↦ ?_
  set η := O \ Kᶜ with hη
  have hηK : η = O ∩ K := by
    ext e
    simp [hη]
  -- in the conditional law the elements of `K` are fixed
  have h1 : mean f (outerValues Kᶜ p η) (fun O ↦ F (O ∩ K) (O \ K)) =
      mean f (outerValues Kᶜ p η) fun B ↦ F (O ∩ K) (B \ K) := by
    rw [mean, mean]
    congr 1
    refine sum_congr rfl fun O' _ ↦ ?_
    by_cases h2 : O' \ Kᶜ = η
    · have h3 : O' ∩ K = O ∩ K := by
        rw [← hηK, ← h2]
        ext e
        simp
      rw [h3]
    · rw [weight_outer_eq_zero Kᶜ sdiff_disjoint h2, mul_zero, mul_zero]
  rw [h1]
  -- the other elements have the smallest law if all elements of `K` are closed
  have h2 : ∀ e, q e ≤ outerValues Kᶜ p η e := fun e ↦ by
    unfold outerValues
    by_cases h3 : e ∈ K
    · rw [hqK e h3]
      split_ifs
      exacts [hp e, zero_le_one, le_rfl]
    · rw [ite_eq_left (mem_compl.2 h3)]
      exact hqp e
  have h3 := mean_le_mean (f := f) hq (outerValues_le_one Kᶜ hp1 η) h2
    (F := fun B ↦ -1 * F (O ∩ K) (B \ K)) fun B B' h ↦ by
      have := hF₂ (O ∩ K) (sdiff_subset_sdiff h (subset_refl K))
      beta_reduce
      linarith
  rw [mean_const_mul, mean_const_mul] at h3
  linarith

end FactorClusters

end LGT

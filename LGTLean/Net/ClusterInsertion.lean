/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ShellComparison

/-!
# Products of spins as functions of the open sets

The random clusters of the products `s_e` of the spins in the sets `S e`, with the couplings `t_e`
and `p_e = 2 t_e/(1 + t_e)` (`LGTLean/Net/SpinClusters.lean`). Given the spins, `e` is open with the
probability `p_e` if `s_e = 1` and never if `s_e = -1`, independently for all `e`. So the mean of a
product over `e` of functions of the state of `e`, open or closed, is a mean of a product of
functions of the signs `s_e` (`LGT.SpinClusters.sum_factor_mul_weight`). Two cases:

* `LGT.SpinClusters.openFactor`: `2/p_e - 1` if `e` is open and `-1` if not gives the sign `s_e`;
* `LGT.SpinClusters.closedFactor`: `(1 + t_e)/(1 - t_e)` if `e` is closed and `-1` if not gives
  `(1 - t_e s_e)/(1 + t_e s_e)`, that is, it reverses the sign of the coupling of `e`.

`LGT.SpinClusters.mean_insertion`: the mean of a product of such factors is a quotient of sums over
the spins. `LGT.SpinClusters.mean_abs_insertion_le`: the factors `1/t_e` and `(1 + t_e)/(1 - t_e)`
are large, but the mean absolute value of a product of `k` factors is at most `3^k`, for every
conditional law given other elements. In a transfer matrix the first factor is an operator that is
diagonal in the spins, and the second one the flip of a link between two time slices.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {S : E → Finset V} {t : E → ℝ}

/-- **Products of functions of the states of the elements.** `α e` is the value for an open element
and `γ e` that for a closed one. -/
theorem sum_factor_mul_weight (ht : ∀ e, 0 ≤ t e) (α γ : E → ℝ) :
    Fintype.card (V → ℤˣ) * (∏ e, (1 + t e)) *
        ∑ O, (∏ e, if e ∈ O then α e else γ e) * weight S (fun e ↦ 2 * t e / (1 + t e)) O =
      ∑ σ, ∏ e, (t e * (1 + spin (S e) σ) * α e + (1 - t e) * γ e) := by
  have h0 : ∀ e, 1 + t e ≠ 0 := fun e ↦ by linarith [ht e]
  have h1 : ∀ σ : V → ℤˣ, ∏ e, (t e * (1 + spin (S e) σ) * α e + (1 - t e) * γ e) =
      (∏ e, (1 + t e)) * ∑ O, (∏ e, if e ∈ O then α e else γ e) *
        (bernoulli (fun e ↦ 2 * t e / (1 + t e)) O * compatible S O σ) := fun σ ↦ by
    have h2 : ∀ e, t e * (1 + spin (S e) σ) * α e + (1 - t e) * γ e = (1 + t e) *
        (α e * (2 * t e / (1 + t e)) * (if spin (S e) σ = 1 then 1 else 0) +
          γ e * (1 - 2 * t e / (1 + t e))) := fun e ↦ by
      have := h0 e
      rw [half_one_add_spin]
      field_simp
      ring
    rw [prod_congr rfl fun e _ ↦ h2 e, prod_mul_distrib]
    refine congrArg _ ((prod_add _ _ _).trans ?_)
    rw [powerset_univ]
    refine sum_congr rfl fun O _ ↦ ?_
    have h3 : (∏ e, if e ∈ O then α e else γ e) = (∏ e ∈ O, α e) * ∏ e ∈ univ \ O, γ e := by
      rw [← prod_mul_prod_compl O, compl_eq_univ_sdiff]
      exact congrArg₂ _ (prod_congr rfl fun e he ↦ ite_eq_left he)
        (prod_congr rfl fun e he ↦ ite_eq_right (mem_sdiff.1 he).2)
    rw [bernoulli_eq, compatible, h3, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
    ring
  have h4 : ∀ O : Finset E, ∑ σ : V → ℤˣ, (∏ e, if e ∈ O then α e else γ e) *
      (bernoulli (fun e ↦ 2 * t e / (1 + t e)) O * compatible S O σ) =
        Fintype.card (V → ℤˣ) * ((∏ e, if e ∈ O then α e else γ e) *
          weight S (fun e ↦ 2 * t e / (1 + t e)) O) := fun O ↦ by
    have h3 := sum_chi_mul_compatible (S := S) O 0
    simp only [show ∀ σ : V → ℤˣ, chi 0 σ = 1 from fun σ ↦ by simp [chi], one_mul,
      Submodule.zero_mem, ite_true] at h3
    rw [← mul_sum, ← mul_sum, h3, weight]
    ring
  rw [sum_congr rfl fun σ _ ↦ h1 σ, ← mul_sum, sum_comm, sum_congr rfl fun O _ ↦ h4 O, ← mul_sum]
  ring

/-- The factor of an element whose insertion is the sign of the element. -/
def openFactor (t : E → ℝ) (e : E) (O : Finset E) : ℝ := if e ∈ O then 1 / t e else -1

/-- The factor of an element whose insertion reverses the sign of its coupling. -/
def closedFactor (t : E → ℝ) (e : E) (O : Finset E) : ℝ :=
  if e ∈ O then -1 else (1 + t e) / (1 - t e)

/-- The product of the factors, `I` for the signs and `I'` for the reversed couplings. -/
def insertion (t : E → ℝ) (I I' : Finset E) (O : Finset E) : ℝ :=
  (∏ e ∈ I, openFactor t e O) * ∏ e ∈ I', closedFactor t e O

/-- The couplings with the signs reversed on `I'`. -/
def reversed (t : E → ℝ) (I' : Finset E) (e : E) : ℝ := if e ∈ I' then -t e else t e

/-- The weight with reversed couplings. -/
theorem coupledWeight_reversed (ht : ∀ e, 0 ≤ t e) {I' : Finset E} (hI' : ∀ e ∈ I', t e < 1)
    (σ : V → ℤˣ) : coupledWeight S (reversed t I') σ =
      (∏ e ∈ I', (1 - t e * spin (S e) σ) / (1 + t e * spin (S e) σ)) * coupledWeight S t σ := by
  have h1 : ∀ e, 1 + reversed t I' e * spin (S e) σ = (if e ∈ I' then
      (1 - t e * spin (S e) σ) / (1 + t e * spin (S e) σ) else 1) * (1 + t e * spin (S e) σ) :=
    fun e ↦ by
      rw [reversed]
      split_ifs with he
      · have h2 : 1 + t e * spin (S e) σ ≠ 0 := by
          rcases spin_eq (S e) σ with h | h <;> rw [h] <;> linarith [ht e, hI' e he]
        rw [div_mul_cancel₀ _ h2]
        ring
      · rw [one_mul]
  rw [coupledWeight, prod_congr rfl fun e _ ↦ h1 e, prod_mul_distrib, prod_ite_mem, univ_inter]
  rfl

/-- **The mean of a product of insertions.** -/
theorem mean_insertion (ht : ∀ e, 0 ≤ t e) {I I' : Finset E} (hI : ∀ e ∈ I, 0 < t e)
    (hI' : ∀ e ∈ I', t e < 1) (hII : Disjoint I I') :
    mean S (fun e ↦ 2 * t e / (1 + t e)) (insertion t I I') =
      (∑ σ, (∏ e ∈ I, spin (S e) σ) * coupledWeight S (reversed t I') σ) /
        ∑ σ, coupledWeight S t σ := by
  set α : E → ℝ := fun e ↦ if e ∈ I then 1 / t e else if e ∈ I' then -1 else 1 with hα
  set γ : E → ℝ := fun e ↦ if e ∈ I then -1 else if e ∈ I' then (1 + t e) / (1 - t e) else 1
    with hγ
  have hdis : ∀ e ∈ I', e ∉ I := fun e he he' ↦ disjoint_left.1 hII he' he
  have h1 : ∀ O : Finset E, insertion t I I' O = ∏ e, if e ∈ O then α e else γ e := fun O ↦ by
    have h2 : ∀ e, (if e ∈ O then α e else γ e) = (if e ∈ I then openFactor t e O else 1) *
        if e ∈ I' then closedFactor t e O else 1 := fun e ↦ by
      by_cases he : e ∈ I
      · have he' : e ∉ I' := fun h ↦ hdis e h he
        simp [hα, hγ, he, he', openFactor]
      · by_cases he' : e ∈ I' <;> simp [hα, hγ, he, he', closedFactor]
    rw [insertion, prod_congr rfl fun e _ ↦ h2 e, prod_mul_distrib, prod_ite_mem, prod_ite_mem,
      univ_inter, univ_inter]
  have h2 : ∀ (σ : V → ℤˣ) e, t e * (1 + spin (S e) σ) * α e + (1 - t e) * γ e =
      (if e ∈ I then spin (S e) σ else 1) * (1 + reversed t I' e * spin (S e) σ) := fun σ e ↦ by
    have hs := spin_mul_spin (S e) (S e) σ
    rw [symmDiff_self] at hs
    have hs : spin (S e) σ * spin (S e) σ = 1 := hs.trans (by simp [spin])
    by_cases he : e ∈ I
    · have he' : e ∉ I' := fun h ↦ hdis e h he
      have h3 := (hI e he).ne'
      simp only [hα, hγ, reversed, ite_eq_left he, ite_eq_right he']
      field_simp
      linear_combination (-t e) * hs
    · by_cases he' : e ∈ I'
      · have h3 : 1 - t e ≠ 0 := by linarith [hI' e he']
        simp only [hα, hγ, reversed, ite_eq_right he, ite_eq_left he']
        field_simp
        ring
      · simp only [hα, hγ, reversed, ite_eq_right he, ite_eq_right he']
        ring
  have h3 := sum_factor_mul_weight (S := S) ht α γ
  have h4 : ∀ σ : V → ℤˣ, ∏ e, (t e * (1 + spin (S e) σ) * α e + (1 - t e) * γ e) =
      (∏ e ∈ I, spin (S e) σ) * coupledWeight S (reversed t I') σ := fun σ ↦ by
    rw [prod_congr rfl fun e _ ↦ h2 σ e, prod_mul_distrib, prod_ite_mem, univ_inter]
    rfl
  simp only [h4, ← h1] at h3
  have h5 : (Fintype.card (V → ℤˣ) : ℝ) * (∏ e, (1 + t e)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (prod_pos fun e _ ↦ by linarith [ht e]).ne'
  rw [mean, sum_coupledWeight_eq ht, ← h3, mul_div_mul_left _ _ h5]

/-! ### The size of the insertions -/

/-- **One element**: given the others, `e` is open with a probability of at most `p_e ≤ 2 t_e`, and
closed with a probability of at most `1 - t_e`. -/
theorem weight_pair_le {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {e : E}
    (ht : 0 ≤ t e) (hpt : p e = 2 * t e / (1 + t e)) {O : Finset E} (he : e ∉ O) :
    weight S p (insert e O) ≤ 2 * t e * (weight S p O + weight S p (insert e O)) ∧
      weight S p O ≤ (1 - t e) * (weight S p O + weight S p (insert e O)) := by
  classical
  have h1 := one_sub_mul_weight_insert (S := S) (p := p) he
  have ha := weight_nonneg (S := S) hp hp1 O
  have hb := weight_nonneg (S := S) hp hp1 (insert e O)
  set a := weight S p O
  set b := weight S p (insert e O)
  have h0 : 0 < 1 + t e := by linarith
  have h2 : (1 - t e) * b =
      2 * t e * (if indicatorTwo (S e) ∈ openSpan S O then 1 else 1 / 2) * a := by
    rw [hpt] at h1
    field_simp at h1
    linear_combination h1
  have hta : 0 ≤ t e * a := mul_nonneg ht ha
  have htb : 0 ≤ t e * b := mul_nonneg ht hb
  split_ifs at h2 <;> constructor <;> nlinarith

/-- A sum over all sets in pairs with and without `e`. -/
theorem sum_eq_sum_pairs (e : E) (f : Finset E → ℝ) :
    ∑ O, f O = ∑ O with e ∉ O, (f O + f (insert e O)) := by
  rw [sum_add_distrib, ← sum_filter_not_add_sum_filter univ (fun O ↦ e ∈ O)]
  congr 1
  refine sum_bij' (fun O _ ↦ O.erase e) (fun O _ ↦ insert e O) (fun O _ ↦ ?_) (fun O _ ↦ ?_)
    (fun O hO ↦ insert_erase (mem_filter.1 hO).2) (fun O hO ↦ erase_insert (mem_filter.1 hO).2)
    fun O hO ↦ by rw [insert_erase (mem_filter.1 hO).2]
  · exact mem_filter.2 ⟨mem_univ _, notMem_erase e O⟩
  · exact mem_filter.2 ⟨mem_univ _, mem_insert_self e O⟩

/-- **One insertion costs at most a factor of three**, for every function `F ≥ 0` of the other
elements. -/
theorem sum_factor_le {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {e : E} (ht : 0 ≤ t e)
    (ht1 : t e ≤ 1) (hpt : p e = 2 * t e / (1 + t e)) {F : Finset E → ℝ} (hF : ∀ O, 0 ≤ F O)
    (hFe : ∀ O, F (insert e O) = F O) :
    (0 < t e → ∑ O, |openFactor t e O| * F O * weight S p O ≤ 3 * ∑ O, F O * weight S p O) ∧
      (t e < 1 → ∑ O, |closedFactor t e O| * F O * weight S p O ≤
        3 * ∑ O, F O * weight S p O) := by
  constructor <;> intro h <;> rw [sum_eq_sum_pairs e,
    sum_eq_sum_pairs e fun O ↦ F O * weight S p O, mul_sum] <;> refine sum_le_sum fun O hO ↦ ?_ <;>
    have he := (mem_filter.1 hO).2 <;>
    obtain ⟨h1, h2⟩ := weight_pair_le (S := S) hp hp1 ht hpt he <;>
    have ha := weight_nonneg (S := S) hp hp1 O <;>
    have hb := weight_nonneg (S := S) hp hp1 (insert e O) <;> rw [hFe]
  · rw [openFactor, openFactor, ite_eq_right he, ite_eq_left (mem_insert_self e O), abs_neg, abs_one,
      abs_of_pos (one_div_pos.2 h)]
    have h3 : 1 / t e * weight S p (insert e O) ≤
        2 * (weight S p O + weight S p (insert e O)) := by
      rw [one_div, inv_mul_le_iff₀ h]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (hF O)
    have h5 := mul_nonneg (hF O) hb
    linarith
  · have h0 : 0 < 1 - t e := sub_pos.2 h
    rw [closedFactor, closedFactor, ite_eq_right he, ite_eq_left (mem_insert_self e O), abs_neg,
      abs_one, abs_of_nonneg (div_nonneg (by linarith) h0.le)]
    have h3 : (1 + t e) / (1 - t e) * weight S p O ≤
        2 * (weight S p O + weight S p (insert e O)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h0]
      have h4 : (1 + t e) * weight S p O ≤ 2 * weight S p O :=
        mul_le_mul_of_nonneg_right (by linarith) ha
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (hF O)
    have h5 := mul_nonneg (hF O) ha
    linarith

/-- **The size of a product of insertions**: its mean absolute value is at most `3` to the power of
their number, also for all conditional laws given other elements. -/
theorem mean_abs_insertion_le {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    {I I' : Finset E} (hII : Disjoint I I') (ht : ∀ e ∈ I ∪ I', 0 ≤ t e ∧ t e ≤ 1)
    (hpt : ∀ e ∈ I ∪ I', p e = 2 * t e / (1 + t e)) (hI : ∀ e ∈ I, 0 < t e)
    (hI' : ∀ e ∈ I', t e < 1) :
    mean S p (fun O ↦ |insertion t I I' O|) ≤ 3 ^ (I.card + I'.card) := by
  have hZ : 0 ≤ ∑ O, weight S p O := sum_nonneg fun O _ ↦ weight_nonneg hp hp1 O
  have key : ∀ J : Finset E, J ⊆ I ∪ I' → ∑ O, (∏ e ∈ J, |if e ∈ I then openFactor t e O else
      closedFactor t e O|) * weight S p O ≤ 3 ^ J.card * ∑ O, weight S p O := fun J ↦ by
    induction J using Finset.induction_on with
    | empty => simp
    | insert e J he ih =>
      intro hJ
      have heI := hJ (mem_insert_self e J)
      have h1 := sum_factor_le (S := S) hp hp1 (ht e heI).1 (ht e heI).2 (hpt e heI)
        (F := fun O ↦ ∏ e ∈ J, |if e ∈ I then openFactor t e O else closedFactor t e O|)
        (fun O ↦ prod_nonneg fun _ _ ↦ abs_nonneg _) fun O ↦ prod_congr rfl fun e' he' ↦ by
          have h2 : e' ≠ e := fun h ↦ he (h ▸ he')
          simp only [openFactor, closedFactor, mem_insert, h2, false_or]
      have h2 := ih ((subset_insert e J).trans hJ)
      rw [card_insert_of_notMem he, pow_succ']
      simp only [prod_insert he]
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3)).trans_eq
        (by ring))
      by_cases h3 : e ∈ I
      · simp only [ite_eq_left h3]
        exact h1.1 (hI e h3)
      · simp only [ite_eq_right h3]
        exact h1.2 (hI' e ((mem_union.1 heI).resolve_left h3))
  have h1 : ∀ O, |insertion t I I' O| =
      ∏ e ∈ I ∪ I', |if e ∈ I then openFactor t e O else closedFactor t e O| := fun O ↦ by
    rw [insertion, abs_mul, abs_prod, abs_prod, prod_union hII]
    refine congrArg₂ _ (prod_congr rfl fun e he ↦ by rw [ite_eq_left he])
      (prod_congr rfl fun e he ↦ by rw [ite_eq_right (disjoint_right.1 hII he)])
  rw [mean]
  refine div_le_of_le_mul₀ hZ (by positivity) ?_
  simp only [h1]
  rw [← card_union_of_disjoint hII]
  exact key _ Subset.rfl

end LGT.SpinClusters

end

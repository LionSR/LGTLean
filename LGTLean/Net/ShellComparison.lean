/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpinClusters

/-!
# Comparison of two random cluster laws through a shell

Let `p ≤ p'` be two sets of probabilities for the random clusters of
`LGTLean/Net/SpinClusters.lean` that agree on a set `K` of elements (the elements inside a box), and
let `F` be a function of the open elements. The difference of the two means of `F` is
estimated without a coupling of the laws and without an exploration.

* `LGT.SpinClusters.outerValues K p η` — the probabilities `p` in `K`, and the values `η` outside
  `K` (`1` for the elements of `η`, `0` for the others). The mean of `F` for these probabilities is
  the conditional mean of `F` given `η`, and the mean of `F` is the mean of its conditional means
  (`LGT.SpinClusters.sum_mul_weight_eq_outer`).
* `LGT.SpinClusters.sum_shell_le` — if `H` with `0 ≤ H ≤ 1` depends on the elements of a set `Q`
  only, its two means differ by at most the sum over `i ∈ Q` of the differences of the
  probabilities that `i` is open. *Reason:* `|O ∩ Q| ± H(O)` is increasing.
* `LGT.SpinClusters.mean_sub_mean_le` — **let the conditional means of `F` given the elements
  outside `K` be in an interval of the length `ℓ`, and let them be determined by the elements of `Q`
  whenever these are in a set of good configurations. Then**

  `mean' F - mean F ≤ ℓ (∑_{i ∈ Q} (P'(i open) - P(i open)) + P'(Q is not good))`.

With `Q` a shell around the box `K` this bounds the influence of the boundary of a large box by the
influence in the small box `K`, times the influence of the boundary on the elements of the shell.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

noncomputable section

namespace LGT.SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {S : E → Finset V} {p p' : E → ℝ}

omit [Fintype V] [DecidableEq V] in
/-- The probabilities of the sets add up to one. -/
theorem sum_bernoulli (p : E → ℝ) : ∑ O, bernoulli p O = 1 := by
  have h1 := (Finset.prod_add p (fun e ↦ 1 - p e) univ).symm
  rw [prod_congr rfl fun e _ ↦ add_sub_cancel (p e) 1, prod_const_one] at h1
  rw [← h1, ← Finset.powerset_univ]
  exact sum_congr rfl fun O _ ↦ bernoulli_eq p O

/-- The sum of the weights is positive. -/
theorem sum_weight_pos_of_mem (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    0 < ∑ O, weight S p O := by
  have h1 : (1 / 2 : ℝ) ^ Fintype.card V ≤ ∑ O, weight S p O := by
    calc (1 / 2 : ℝ) ^ Fintype.card V = ∑ O, bernoulli p O * (1 / 2) ^ Fintype.card V := by
          rw [← sum_mul, sum_bernoulli, one_mul]
      _ ≤ _ := sum_le_sum fun O _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Submodule.finrank_le _).trans
          (by simp))) (bernoulli_nonneg hp hp1 O)
  exact lt_of_lt_of_le (by positivity) h1

variable (S) in
/-- **The mean of a function of the open elements.** -/
def mean (p : E → ℝ) (F : Finset E → ℝ) : ℝ :=
  (∑ O, F O * weight S p O) / ∑ O, weight S p O

theorem mean_mul (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (F : Finset E → ℝ) :
    mean S p F * ∑ O, weight S p O = ∑ O, F O * weight S p O :=
  div_mul_cancel₀ _ (sum_weight_pos_of_mem hp hp1).ne'

theorem mean_const (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (c : ℝ) :
    mean S p (fun _ ↦ c) = c := by
  rw [mean, ← mul_sum, mul_div_cancel_right₀ _ (sum_weight_pos_of_mem hp hp1).ne']

theorem mean_add (F G : Finset E → ℝ) :
    mean S p (fun O ↦ F O + G O) = mean S p F + mean S p G := by
  simp only [mean, add_mul, sum_add_distrib, add_div]

theorem mean_const_mul (c : ℝ) (F : Finset E → ℝ) :
    mean S p (fun O ↦ c * F O) = c * mean S p F := by
  simp only [mean, mul_assoc, ← mul_sum, mul_div_assoc]

theorem mean_sum {ι : Type*} (Q : Finset ι) (F : ι → Finset E → ℝ) :
    mean S p (fun O ↦ ∑ i ∈ Q, F i O) = ∑ i ∈ Q, mean S p (F i) := by
  simp only [mean, sum_mul]
  rw [sum_comm, sum_div]

theorem mean_mono (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {F G : Finset E → ℝ}
    (h : ∀ O, F O ≤ G O) : mean S p F ≤ mean S p G :=
  div_le_div_of_nonneg_right (sum_le_sum fun O _ ↦
    mul_le_mul_of_nonneg_right (h O) (weight_nonneg hp hp1 O)) (sum_weight_pos_of_mem hp hp1).le

/-- **The mean of an increasing function increases in the probabilities.** -/
theorem mean_le_mean (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {F : Finset E → ℝ} (hF : Monotone F) : mean S p F ≤ mean S p' F := by
  have hp1' := fun e ↦ (h e).trans (hp1 e)
  have hp' := fun e ↦ (hp e).trans (h e)
  -- subtract the smallest value
  have h1 : mean S p (fun O ↦ F O - F ∅) ≤ mean S p' fun O ↦ F O - F ∅ := by
    have h2 := holley (S := S) (F := fun O ↦ F O - F ∅) (A := fun _ ↦ 1) (B := fun _ ↦ 1) hp hp1 h
      (fun O ↦ sub_nonneg.2 (hF (empty_subset O))) (fun O O' hO ↦ sub_le_sub_right (hF hO) _)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) fun _ _ ↦ le_rfl
    simp only [one_mul] at h2
    rw [mean, mean, div_le_div_iff₀ (sum_weight_pos_of_mem hp hp1') (sum_weight_pos_of_mem hp' hp1)]
    linarith
  have h2 : ∀ {q : E → ℝ}, (∀ e, 0 ≤ q e) → (∀ e, q e ≤ 1) →
      mean S q (fun O ↦ F O - F ∅) = mean S q F - F ∅ := fun {q} hq hq1 ↦ by
    have h3 := mean_add (S := S) (p := q) F fun _ ↦ -F ∅
    rw [mean_const hq hq1] at h3
    simpa only [← sub_eq_add_neg] using h3
  rw [h2 hp hp1', h2 hp' hp1] at h1
  linarith

/-! ### Given values outside a set -/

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

/-- The weight for given values outside `K`. -/
theorem weight_eq_outer (O : Finset E) : weight S p O =
    (∏ e ∈ Kᶜ, if e ∈ O then p e else 1 - p e) * weight S (outerValues K p (O \ K)) O := by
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
    weight S (outerValues K p η) O = 0 := by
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
    ∑ O, F O * weight S p O =
      ∑ O, mean S (outerValues K p (O \ K)) F * weight S p O := by
  have h1 : ∀ (η : Finset E), Disjoint η K → ∀ F : Finset E → ℝ,
      ∑ O with O \ K = η, F O * weight S p O =
        (∏ e ∈ Kᶜ, if e ∈ η then p e else 1 - p e) *
          ∑ O, F O * weight S (outerValues K p η) O := fun η hη F ↦ by
    rw [← sum_filter_add_sum_filter_not univ (fun O ↦ O \ K = η) fun O ↦
      F O * weight S (outerValues K p η) O, sum_eq_zero (s := univ.filter fun O ↦ ¬O \ K = η)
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
  rw [← sum_fiberwise univ (fun O ↦ O \ K) fun O ↦ F O * weight S p O,
    ← sum_fiberwise univ (fun O ↦ O \ K) fun O ↦
      mean S (outerValues K p (O \ K)) F * weight S p O]
  refine sum_congr rfl fun η _ ↦ ?_
  by_cases hη : Disjoint η K
  · have h2 : ∑ O with O \ K = η, mean S (outerValues K p (O \ K)) F * weight S p O =
        ∑ O with O \ K = η, mean S (outerValues K p η) F * weight S p O :=
      sum_congr rfl fun O hO ↦ by rw [(mem_filter.1 hO).2]
    rw [h1 η hη, h2, h1 η hη fun _ ↦ mean S (outerValues K p η) F, ← mul_sum,
      mean_mul (outerValues_nonneg K hp η) (outerValues_le_one K hp1 η)]
  · have h2 : univ.filter (fun O : Finset E ↦ O \ K = η) = ∅ :=
      filter_eq_empty_iff.2 fun O _ h ↦ hη (h ▸ sdiff_disjoint)
    rw [h2, sum_empty, sum_empty]

theorem mean_eq_outer (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (F : Finset E → ℝ) :
    mean S p F = mean S p fun O ↦ mean S (outerValues K p (O \ K)) F := by
  rw [mean, sum_mul_weight_eq_outer K hp hp1]
  rfl

/-! ### The comparison -/

/-- The probability that an element is open. -/
def openProb (S : E → Finset V) (p : E → ℝ) (i : E) : ℝ := mean S p fun O ↦ if i ∈ O then 1 else 0

/-- **Functions of the elements of `Q`.** If `0 ≤ H ≤ 1` depends on `O ∩ Q` only, then
`|O ∩ Q| - H(O)` is increasing. -/
theorem sum_shell_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {Q : Finset E} {H : Finset E → ℝ} (hH0 : ∀ O, 0 ≤ H O) (hH1 : ∀ O, H O ≤ 1)
    (hHQ : ∀ O O', O ∩ Q = O' ∩ Q → H O = H O') :
    mean S p' H - mean S p H ≤ ∑ i ∈ Q, (openProb S p' i - openProb S p i) := by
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
  have h1 := mean_le_mean (S := S) hp hp1 h hmono
  rw [mean_add, mean_add, mean_sum, mean_sum, mean_const_mul, mean_const_mul] at h1
  rw [sum_sub_distrib]
  simp only [openProb]
  linarith

open scoped Classical in
/-- **The comparison through a shell.** See the module docstring. -/
theorem mean_sub_mean_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (hK : ∀ e ∈ K, p e = p' e) {F : Finset E → ℝ} {c ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlow : ∀ η, c ≤ mean S (outerValues K p η) F)
    (hupp : ∀ η, mean S (outerValues K p η) F ≤ c + ℓ)
    {Q : Finset E} (hQK : Disjoint Q K) {good : Set (Finset E)}
    (hgood : ∀ η η', η ∩ Q ∈ good → η ∩ Q = η' ∩ Q →
      mean S (outerValues K p η) F = mean S (outerValues K p η') F) :
    mean S p' F - mean S p F ≤ ℓ * (∑ i ∈ Q, (openProb S p' i - openProb S p i) +
      mean S p' fun O ↦ if O ∩ Q ∈ good then 0 else 1) := by
  have hp1' := fun e ↦ (h e).trans (hp1 e)
  have hp' := fun e ↦ (hp e).trans (h e)
  set X : Finset E → ℝ := fun η ↦ mean S (outerValues K p η) F with hX
  have hQ : ∀ O : Finset E, (O \ K) ∩ Q = O ∩ Q := fun O ↦ by
    ext e
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h1 ↦ ⟨h1.1.1, h1.2⟩, fun h1 ↦ ⟨⟨h1.1, disjoint_left.1 hQK h1.2⟩, h1.2⟩⟩
  have e1 : mean S p F = mean S p fun O ↦ X (O \ K) := mean_eq_outer K hp hp1' F
  have e2 : mean S p' F = mean S p' fun O ↦ X (O \ K) := by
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
  have h1 := sum_shell_le (S := S) hp hp1 h (Q := Q) (H := H)
    (fun O ↦ by simp only [hH]; split_ifs; exacts [hG0 O, le_rfl])
    (fun O ↦ by simp only [hH]; split_ifs; exacts [hG1 O, zero_le_one]) hHQ
  have h2 : mean S p H ≤ mean S p G := mean_mono hp hp1' fun O ↦ by
    simp only [hH]; split_ifs; exacts [le_rfl, hG0 O]
  have h3 : mean S p' G ≤ mean S p' H + mean S p' fun O ↦ if O ∩ Q ∈ good then 0 else 1 := by
    rw [← mean_add]
    refine mean_mono hp' hp1 fun O ↦ ?_
    simp only [hH]
    split_ifs
    · rw [add_zero]
    · rw [zero_add]; exact hG1 O
  have h4 : ∀ {q : E → ℝ}, (∀ e, 0 ≤ q e) → (∀ e, q e ≤ 1) →
      mean S q (fun O ↦ X (O \ K)) = c + ℓ * mean S q G := fun {q} hq hq1 ↦ by
    have h5 := mean_add (S := S) (p := q) (fun _ ↦ c) fun O ↦ ℓ * G O
    rw [mean_const hq hq1, mean_const_mul] at h5
    rw [← h5]
    refine congrArg _ (funext fun O ↦ ?_)
    simp only [hG]
    field_simp
    ring
  rw [e1, e2, h4 hp hp1', h4 hp' hp1]
  have h5 : ℓ * (mean S p' G - mean S p G) ≤ ℓ * (∑ i ∈ Q, (openProb S p' i - openProb S p i) +
      mean S p' fun O ↦ if O ∩ Q ∈ good then 0 else 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hℓ
  linarith

end LGT.SpinClusters

end

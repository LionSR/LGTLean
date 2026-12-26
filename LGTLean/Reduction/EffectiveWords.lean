/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveSymmetry

/-!
# The effective terms of a sum of couplings: single couplings and pairs

Let the perturbation be a sum of families `t_i`, one for every coupling `i`. The effective terms of
`LGTLean/Reduction/FluxTwoSteps.lean` are a sum over words of two to four couplings. Let `L` be a
real linear function of the families, for example the expectation in one state without energy.

* **Selection rule** (`LGT.PatternGap.IsAveraged`): if a coupling `i` averages to zero over a finite
  set of symmetries that leave `L` and the couplings in `s` invariant, `L` vanishes on the words
  that contain `i` once and otherwise couplings in `s`.
* **If this holds for all words in which a coupling occurs once, only words with one or two
  different couplings remain**, and `L` of the effective terms is the sum of its values for the
  single couplings and of the interactions of the pairs
  (`LGT.PatternGap.effectiveTerms_sum_eq_pairs`). For a centre `ℤ_N`, `N ≥ 3`, of a gauge group
  this is the case.
* **Two couplings with disjoint supports do not interact**
  (`LGT.PatternGap.effectiveTerms_add_of_disjoint`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
  {T T₁ T₂ T₃ T₄ : OpFamily 𝔼 κ} {t : ι → OpFamily 𝔼 κ} {L : OpFamily 𝔼 κ →ₗ[ℝ] ℝ}

/-! ### Sums in the arguments -/

section Sums

variable (s : Finset ι) (t : ι → OpFamily 𝔼 κ)

theorem wordTwo_sum_left : wordTwo I hJ hh (∑ i ∈ s, t i) T₂ =
    ∑ i ∈ s, wordTwo I hJ hh (t i) T₂ := by
  simp only [wordTwo, map_sum, LinearMap.sum_apply]

theorem wordTwo_sum_right : wordTwo I hJ hh T₁ (∑ i ∈ s, t i) =
    ∑ i ∈ s, wordTwo I hJ hh T₁ (t i) := by
  simp only [wordTwo, map_sum, Finset.smul_sum]

theorem wordThree_sum₁ : wordThree I hJ hh (∑ i ∈ s, t i) T₂ T₃ =
    ∑ i ∈ s, wordThree I hJ hh (t i) T₂ T₃ := by
  simp only [wordThree, map_sum, LinearMap.sum_apply]

theorem wordThree_sum₂ : wordThree I hJ hh T₁ (∑ i ∈ s, t i) T₃ =
    ∑ i ∈ s, wordThree I hJ hh T₁ (t i) T₃ := by
  simp only [wordThree, map_sum, LinearMap.sum_apply]

theorem wordThree_sum₃ : wordThree I hJ hh T₁ T₂ (∑ i ∈ s, t i) =
    ∑ i ∈ s, wordThree I hJ hh T₁ T₂ (t i) := by
  simp only [wordThree, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]

theorem wordFour_sum₁ : wordFour I hJ hh (∑ i ∈ s, t i) T₂ T₃ T₄ =
    ∑ i ∈ s, wordFour I hJ hh (t i) T₂ T₃ T₄ := by
  simp only [wordFour, map_sum, LinearMap.sum_apply, Finset.sum_add_distrib]

theorem wordFour_sum₂ : wordFour I hJ hh T₁ (∑ i ∈ s, t i) T₃ T₄ =
    ∑ i ∈ s, wordFour I hJ hh T₁ (t i) T₃ T₄ := by
  simp only [wordFour, map_sum, LinearMap.sum_apply, Finset.sum_add_distrib]

theorem wordFour_sum₃ : wordFour I hJ hh T₁ T₂ (∑ i ∈ s, t i) T₄ =
    ∑ i ∈ s, wordFour I hJ hh T₁ T₂ (t i) T₄ := by
  simp only [wordFour, map_sum, LinearMap.sum_apply, Finset.smul_sum, Finset.sum_add_distrib]

theorem wordFour_sum₄ : wordFour I hJ hh T₁ T₂ T₃ (∑ i ∈ s, t i) =
    ∑ i ∈ s, wordFour I hJ hh T₁ T₂ T₃ (t i) := by
  simp only [wordFour, map_sum, Finset.smul_sum, map_add, Finset.sum_add_distrib]

end Sums

/-! ### Words -/

variable (ι) in
/-- The words of two, three and four couplings. -/
abbrev Word : Type _ := (ι × ι) ⊕ (ι × ι × ι) ⊕ (ι × ι × ι × ι)

namespace Word

/-- The couplings of a word. -/
def letters [DecidableEq ι] : Word ι → Finset ι :=
  Sum.elim (fun w ↦ {w.1, w.2}) (Sum.elim (fun w ↦ {w.1, w.2.1, w.2.2})
    fun w ↦ {w.1, w.2.1, w.2.2.1, w.2.2.2})

variable (I t L) in
/-- The value of a word. -/
def value : Word ι → ℝ :=
  Sum.elim (fun w ↦ L (wordTwo I hJ hh (t w.1) (t w.2)))
    (Sum.elim (fun w ↦ L (wordThree I hJ hh (t w.1) (t w.2.1) (t w.2.2)))
      fun w ↦ L (wordFour I hJ hh (t w.1) (t w.2.1) (t w.2.2.1) (t w.2.2.2)))

end Word

/-- **The effective terms of a sum of couplings as a sum over words.** -/
theorem effectiveTerms_sum_eq [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    L (effectiveTerms I hJ hh (∑ i ∈ s, t i)) =
      ∑ w : Word ι with w.letters ⊆ s, w.value I hJ hh t L := by
  have h2 : ∀ f : ι → ℝ, ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := fun f ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [effectiveTerms_eq_words, map_add, map_add, Finset.sum_filter, Fintype.sum_sum_type,
    Fintype.sum_sum_type, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [wordTwo_sum_left]
    simp only [wordTwo_sum_right, map_sum, h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Word.letters, Word.value, Finset.insert_subset_iff, hi]
    · symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Word.letters, Finset.insert_subset_iff, hi]
  · rw [wordThree_sum₁]
    simp only [wordThree_sum₂]
    simp only [wordThree_sum₃, map_sum, h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Word.letters, Word.value, Finset.insert_subset_iff, hi, hj]
      · symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [Word.letters, Finset.insert_subset_iff, hj]
    · symm
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Word.letters, Finset.insert_subset_iff, hi]
  · rw [wordFour_sum₁]
    simp only [wordFour_sum₂]
    simp only [wordFour_sum₃]
    simp only [wordFour_sum₄, map_sum, h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [Word.letters, Word.value, Finset.insert_subset_iff, hi, hj, hk]
        · symm
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp [Word.letters, Finset.insert_subset_iff, hk]
      · symm
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Word.letters, Finset.insert_subset_iff, hj]
    · symm
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦
        Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Word.letters, Finset.insert_subset_iff, hi]

/-- A sum over sets of one or two elements, from the sums over the subsets. -/
theorem sum_eq_sum_pairs {W : Type*} [Fintype W] [Fintype ι] [DecidableEq ι] {l : W → Finset ι}
    {m : W → ℝ} (hm : ∀ w, m w ≠ 0 → (l w).Nonempty ∧ (l w).card ≤ 2) :
    ∑ w, m w = ∑ i, ∑ w with l w ⊆ {i}, m w +
      ∑ u ∈ Finset.powersetCard 2 Finset.univ,
        (∑ w with l w ⊆ u, m w - ∑ i ∈ u, ∑ w with l w ⊆ {i}, m w) := by
  have h1 : ∀ i, ∑ w with l w ⊆ {i}, m w = ∑ w, if l w = {i} then m w else 0 := fun i ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : m w = 0
    · simp [hw]
    · simp only [(hm w hw).1.subset_singleton_iff]
  have h2 : ∀ u ∈ Finset.powersetCard 2 (Finset.univ : Finset ι),
      ∑ w with l w ⊆ u, m w - ∑ i ∈ u, ∑ w with l w ⊆ {i}, m w =
        ∑ w, if l w = u then m w else 0 := fun u hu ↦ by
    have hu2 := (Finset.mem_powersetCard.1 hu).2
    simp only [h1]
    rw [Finset.sum_comm, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : m w = 0
    · simp [hw]
    obtain ⟨h3, h4⟩ := hm w hw
    have h5 : 0 < (l w).card := h3.card_pos
    by_cases h6 : (l w).card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h6
      have h7 : ({a} : Finset ι) ≠ u := fun h ↦ by rw [← h] at hu2; simp at hu2
      simp only [ha, Finset.singleton_subset_iff, Finset.singleton_inj, h7, ite_false,
        Finset.sum_ite_eq]
      simp
    · have h7 : ∀ i, l w ≠ {i} := fun i h ↦ h6 (by rw [h]; simp)
      simp only [h7, ite_false, Finset.sum_const_zero, sub_zero]
      have h8 : l w ⊆ u ↔ l w = u :=
        ⟨fun h ↦ Finset.eq_of_subset_of_card_le h (by omega), fun h ↦ h.le⟩
      simp only [h8]
  rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm,
    Finset.sum_comm (s := Finset.powersetCard 2 Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : m w = 0
  · simp [hw]
  obtain ⟨h3, h4⟩ := hm w hw
  have h5 : 0 < (l w).card := h3.card_pos
  rw [Finset.sum_ite_eq]
  by_cases h6 : (l w).card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h6
    simp only [ha, Finset.singleton_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.mem_powersetCard]
    simp
  · have h7 : ∀ i, l w ≠ {i} := fun i h ↦ h6 (by rw [h]; simp)
    simp only [h7, ite_false, Finset.sum_const_zero, zero_add]
    rw [ite_eq_left (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩)]

/-! ### The selection rule -/

/-- **The coupling `i` averages to zero** over a finite set of symmetries that leave the function
`L` and the couplings in `s` invariant. -/
def IsAveraged (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (L : OpFamily 𝔼 κ →ₗ[ℝ] ℝ)
    (t : ι → OpFamily 𝔼 κ) (i : ι) (s : Finset ι) : Prop :=
  ∃ (n : ℕ) (W : Fin (n + 1) → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
    (∀ ω, IsEnergySymmetry h I 1 1 (W ω)) ∧ (∀ ω T, L (conjFamily 1 (W ω) T) = L T) ∧
      (∀ ω, ∀ j ∈ s, conjFamily 1 (W ω) (t j) = t j) ∧ ∑ ω, conjFamily 1 (W ω) (t i) = 0

/-- The average of an invariant value. -/
theorem IsAveraged.eq_zero {i : ι} {s : Finset ι} (hi : IsAveraged h I L t i s)
    {f : OpFamily 𝔼 κ → OpFamily 𝔼 κ}
    (hf : ∀ (n : ℕ) (g : Fin (n + 1) → OpFamily 𝔼 κ), f (∑ ω, g ω) = ∑ ω, f (g ω))
    (hW : ∀ W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, IsEnergySymmetry h I 1 1 W →
      (∀ j ∈ s, conjFamily 1 W (t j) = t j) →
        f (conjFamily 1 W (t i)) = conjFamily 1 W (f (t i))) : L (f (t i)) = 0 := by
  obtain ⟨n, W, h1, h2, h3, h4⟩ := hi
  have h0 : f 0 = 0 := by
    have h5 := hf 1 fun _ ↦ 0
    rw [Fin.sum_univ_two, Fin.sum_univ_two, add_zero] at h5
    exact left_eq_add.1 h5
  have h5 : ∑ ω, L (f (conjFamily 1 (W ω) (t i))) = 0 := by
    rw [← map_sum, ← hf, h4, h0, map_zero]
  simp only [hW _ (h1 _) (h3 _), h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_eq_zero] at h5
  exact h5.resolve_left (by positivity)

section Selection

variable [DecidableEq ι]

/-- **The words in which a coupling occurs once vanish.** The condition on the four different
couplings needs one of them only. -/
theorem value_ne_zero (h3 : ∀ i s, i ∉ s → s.card ≤ 2 → IsAveraged h I L t i s)
    (h4 : ∀ u : Finset ι, u.card = 4 → ∃ i ∈ u, IsAveraged h I L t i (u.erase i))
    {w : Word ι} (hw : w.value I hJ hh t L ≠ 0) : w.letters.Nonempty ∧ w.letters.card ≤ 2 := by
  -- the slots of the forms
  have two₁ : ∀ {i j s}, IsAveraged h I L t i s → j ∈ s → L (wordTwo I hJ hh (t i) (t j)) = 0 :=
    fun {i j s} hi hj ↦ hi.eq_zero (f := fun T ↦ wordTwo I hJ hh T (t j))
      (fun n g ↦ wordTwo_sum_left hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j hj]
        exact hW.wordTwo_conjFamily hJ hh
  have three₁ : ∀ {i j k s}, IsAveraged h I L t i s → j ∈ s → k ∈ s →
      L (wordThree I hJ hh (t i) (t j) (t k)) = 0 := fun {i j k s} hi hj hk ↦
    hi.eq_zero (f := fun T ↦ wordThree I hJ hh T (t j) (t k))
      (fun n g ↦ wordThree_sum₁ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j hj, ← hs k hk]
        exact hW.wordThree_conjFamily hJ hh
  have three₂ : ∀ {i j k s}, IsAveraged h I L t i s → j ∈ s → k ∈ s →
      L (wordThree I hJ hh (t j) (t i) (t k)) = 0 := fun {i j k s} hi hj hk ↦
    hi.eq_zero (f := fun T ↦ wordThree I hJ hh (t j) T (t k))
      (fun n g ↦ wordThree_sum₂ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j hj, ← hs k hk]
        exact hW.wordThree_conjFamily hJ hh
  have three₃ : ∀ {i j k s}, IsAveraged h I L t i s → j ∈ s → k ∈ s →
      L (wordThree I hJ hh (t j) (t k) (t i)) = 0 := fun {i j k s} hi hj hk ↦
    hi.eq_zero (f := fun T ↦ wordThree I hJ hh (t j) (t k) T)
      (fun n g ↦ wordThree_sum₃ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j hj, ← hs k hk]
        exact hW.wordThree_conjFamily hJ hh
  have four₁ : ∀ {i j k l s}, IsAveraged h I L t i s → j ∈ s → k ∈ s → l ∈ s →
      L (wordFour I hJ hh (t i) (t j) (t k) (t l)) = 0 := fun {i j k l s} hi hj hk hl ↦
    hi.eq_zero (f := fun T ↦ wordFour I hJ hh T (t j) (t k) (t l))
      (fun n g ↦ wordFour_sum₁ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j hj, ← hs k hk, ← hs l hl]
        exact hW.wordFour_conjFamily hJ hh
  have four₂ : ∀ {i j k l s}, IsAveraged h I L t i s → j ∈ s → k ∈ s → l ∈ s →
      L (wordFour I hJ hh (t j) (t i) (t k) (t l)) = 0 := fun {i j k l s} hi hj hk hl ↦
    hi.eq_zero (f := fun T ↦ wordFour I hJ hh (t j) T (t k) (t l))
      (fun n g ↦ wordFour_sum₂ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j hj, ← hs k hk, ← hs l hl]
        exact hW.wordFour_conjFamily hJ hh
  have four₃ : ∀ {i j k l s}, IsAveraged h I L t i s → j ∈ s → k ∈ s → l ∈ s →
      L (wordFour I hJ hh (t j) (t k) (t i) (t l)) = 0 := fun {i j k l s} hi hj hk hl ↦
    hi.eq_zero (f := fun T ↦ wordFour I hJ hh (t j) (t k) T (t l))
      (fun n g ↦ wordFour_sum₃ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j hj, ← hs k hk, ← hs l hl]
        exact hW.wordFour_conjFamily hJ hh
  have four₄ : ∀ {i j k l s}, IsAveraged h I L t i s → j ∈ s → k ∈ s → l ∈ s →
      L (wordFour I hJ hh (t j) (t k) (t l) (t i)) = 0 := fun {i j k l s} hi hj hk hl ↦
    hi.eq_zero (f := fun T ↦ wordFour I hJ hh (t j) (t k) (t l) T)
      (fun n g ↦ wordFour_sum₄ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j hj, ← hs k hk, ← hs l hl]
        exact hW.wordFour_conjFamily hJ hh
  have hpair : ∀ a b : ι, ({a, b} : Finset ι).card ≤ 2 := fun a b ↦ Finset.card_le_two
  rcases w with ⟨i, j⟩ | ⟨i, j, k⟩ | ⟨i, j, k, l⟩
  · exact ⟨⟨i, by simp [Word.letters]⟩, Finset.card_le_two⟩
  · refine ⟨⟨i, by simp [Word.letters]⟩, ?_⟩
    change L (wordThree I hJ hh (t i) (t j) (t k)) ≠ 0 at hw
    change ({i, j, k} : Finset ι).card ≤ 2
    by_cases h5 : i = j
    · subst h5; simpa using hpair i k
    · by_cases h6 : i = k
      · subst h6
        exact absurd (three₂ (h3 j {i} (by simpa using Ne.symm h5) (by simp)) (by simp)
          (by simp)) hw
      · exact absurd (three₁ (h3 i {j, k} (by simp [h5, h6]) (hpair j k)) (by simp) (by simp)) hw
  · refine ⟨⟨i, by simp [Word.letters]⟩, ?_⟩
    change L (wordFour I hJ hh (t i) (t j) (t k) (t l)) ≠ 0 at hw
    change ({i, j, k, l} : Finset ι).card ≤ 2
    by_cases hij : i = j
    · subst hij
      by_cases hkl : k = l
      · subst hkl; simpa using hpair i k
      · by_cases hik : i = k
        · subst hik; simpa using hpair i l
        · by_cases hil : i = l
          · subst hil
            have h5 : ({i, i, k, i} : Finset ι) = {i, k} := by ext; simp; tauto
            rw [h5]; exact hpair i k
          · exact absurd (four₃ (h3 k {i, l} (by simp [hkl, Ne.symm hik]) (hpair i l))
              (by simp) (by simp) (by simp)) hw
    · by_cases hkl : k = l
      · subst hkl
        by_cases hik : i = k
        · subst hik
          have h5 : ({i, j, i, i} : Finset ι) = {i, j} := by ext; simp; tauto
          rw [h5]; exact hpair i j
        · exact absurd (four₁ (h3 i {j, k} (by simp [hij, hik]) (hpair j k))
            (by simp) (by simp) (by simp)) hw
      · by_cases hik : i = k
        · subst hik
          by_cases hjl : j = l
          · subst hjl
            have h5 : ({i, j, i, j} : Finset ι) = {i, j} := by ext; simp
            rw [h5]; exact hpair i j
          · exact absurd (four₂ (h3 j {i, l} (by simp [Ne.symm hij, hjl]) (hpair i l))
              (by simp) (by simp) (by simp)) hw
        · by_cases hil : i = l
          · subst hil
            by_cases hjk : j = k
            · subst hjk
              have h5 : ({i, j, j, i} : Finset ι) = {i, j} := by ext; simp; tauto
              rw [h5]; exact hpair i j
            · exact absurd (four₂ (h3 j {i, k} (by simp [Ne.symm hij, hjk]) (hpair i k))
                (by simp) (by simp) (by simp)) hw
          · -- `i` differs from the three others
            by_cases hjk : j = k
            · subst hjk
              exact absurd (four₁ (h3 i {j, l} (by simp [hij, hil]) (hpair j l))
                (by simp) (by simp) (by simp)) hw
            · by_cases hjl : j = l
              · subst hjl
                exact absurd (four₁ (h3 i {j, k} (by simp [hij, hik]) (hpair j k))
                  (by simp) (by simp) (by simp)) hw
              · have h5 : ({i, j, k, l} : Finset ι).card = 4 := by
                  rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
                    Finset.card_insert_of_notMem (by simp [hjk, hjl]), Finset.card_pair hkl]
                obtain ⟨m, hm, hma⟩ := h4 _ h5
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl | rfl | rfl
                · exact absurd (four₁ hma (by simp [Ne.symm hij]) (by simp [Ne.symm hik])
                    (by simp [Ne.symm hil])) hw
                · exact absurd (four₂ hma (by simp [hij]) (by simp [Ne.symm hjk])
                    (by simp [Ne.symm hjl])) hw
                · exact absurd (four₃ hma (by simp [hik]) (by simp [hjk])
                    (by simp [Ne.symm hkl])) hw
                · exact absurd (four₄ hma (by simp [hil]) (by simp [hjl]) (by simp [hkl])) hw

/-- **Single couplings and pairs.** If every word in which a coupling occurs once vanishes by a
symmetry, a linear function of the effective terms is the sum of its values for the single couplings
and of the interactions of the pairs. -/
theorem effectiveTerms_sum_eq_pairs [Fintype ι]
    (h3 : ∀ i s, i ∉ s → s.card ≤ 2 → IsAveraged h I L t i s)
    (h4 : ∀ u : Finset ι, u.card = 4 → ∃ i ∈ u, IsAveraged h I L t i (u.erase i)) :
    L (effectiveTerms I hJ hh (∑ i, t i)) = ∑ i, L (effectiveTerms I hJ hh (t i)) +
      ∑ u ∈ Finset.powersetCard 2 Finset.univ, (L (effectiveTerms I hJ hh (∑ i ∈ u, t i)) -
        ∑ i ∈ u, L (effectiveTerms I hJ hh (t i))) := by
  have h5 : ∀ i, L (effectiveTerms I hJ hh (t i)) =
      ∑ w : Word ι with w.letters ⊆ {i}, w.value I hJ hh t L := fun i ↦ by
    rw [← effectiveTerms_sum_eq, Finset.sum_singleton]
  have h6 := sum_eq_sum_pairs (l := Word.letters) (m := Word.value I hJ hh t L)
    fun w hw ↦ value_ne_zero hJ hh h3 h4 hw
  simp only [effectiveTerms_sum_eq, h5]
  rw [← h6]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

end Selection

/-! ### Disjoint supports -/

/-- The family lives on subsets of `Y`. -/
def IsSupportedIn (Y : Finset 𝔼) (T : OpFamily 𝔼 κ) : Prop := ∀ X, ¬X ⊆ Y → T X = 0

omit [Fintype 𝔼] [Fintype B] in
theorem IsSupportedIn.creatorMap {Y : Finset 𝔼} (hT : IsSupportedIn Y T) :
    IsSupportedIn Y (creatorMap h I T) := fun X hX ↦ by
  change creatorPart h I X (T X) + star (creatorPart h I X (T X)) = 0
  rw [hT X hX]; simp [creatorPart]

omit [Fintype 𝔼] in
theorem IsSupportedIn.generatorMap {Y : Finset 𝔼} (hT : IsSupportedIn Y T) :
    IsSupportedIn Y (generatorMap I hJ hh T) := fun X hX ↦ by
  change invEnergy h I X J hJ hh * creatorPart h I X (T X) -
    star (invEnergy h I X J hJ hh * creatorPart h I X (T X)) = 0
  rw [hT X hX]; simp [creatorPart]

omit [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] in
theorem IsSupportedIn.add {Y : Finset 𝔼} (h1 : IsSupportedIn Y T₁) (h2 : IsSupportedIn Y T₂) :
    IsSupportedIn Y (T₁ + T₂) := fun X hX ↦ by rw [Pi.add_apply, h1 X hX, h2 X hX, add_zero]

omit [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] in
theorem IsSupportedIn.smul {Y : Finset 𝔼} (h1 : IsSupportedIn Y T) (r : ℝ) :
    IsSupportedIn Y (r • T) := fun X hX ↦ by rw [Pi.smul_apply, h1 X hX, smul_zero]

omit [Fintype 𝔼] [Fintype B] in
theorem IsSupportedIn.diagonalMap {Y : Finset 𝔼} (hT : IsSupportedIn Y T) :
    IsSupportedIn Y (diagonalMap h I T) := fun X hX ↦ by
  change T X - PatternGap.creatorMap h I T X = 0
  rw [hT X hX, hT.creatorMap X hX, sub_zero]

theorem IsSupportedIn.stepMap {Y : Finset 𝔼} (h1 : IsSupportedIn Y T₁) (h2 : IsSupportedIn Y T₂) :
    IsSupportedIn Y (stepMap I hJ hh T₁ T₂) := fun Z hZ ↦ by
  refine Finset.sum_eq_zero fun X₁ _ ↦ Finset.sum_eq_zero fun X₂ _ ↦ ?_
  split_ifs with h3
  · by_cases h4 : X₁ ⊆ Y
    · have h5 : ¬X₂ ⊆ Y := fun h5 ↦ hZ (h3.1 ▸ Finset.union_subset h4 h5)
      rw [h2 X₂ h5, mul_zero, zero_mul, sub_zero]
    · rw [h1.generatorMap hJ hh X₁ h4, zero_mul, mul_zero, sub_zero]
  · rfl

theorem stepMap_eq_zero_of_disjoint {Y Y' : Finset 𝔼} (hY : Disjoint Y Y')
    (h1 : IsSupportedIn Y T₁) (h2 : IsSupportedIn Y' T₂) : stepMap I hJ hh T₁ T₂ = 0 :=
  funext fun Z ↦ Finset.sum_eq_zero fun X₁ _ ↦ Finset.sum_eq_zero fun X₂ _ ↦ by
    split_ifs with h3
    · by_cases h4 : X₁ ⊆ Y
      · have h5 : ¬X₂ ⊆ Y' := fun h5 ↦ by
          obtain ⟨e, he⟩ := h3.2
          rw [Finset.mem_inter] at he
          exact Finset.disjoint_left.1 hY (h4 he.1) (h5 he.2)
        rw [h2 X₂ h5, mul_zero, zero_mul, sub_zero]
      · rw [h1.generatorMap hJ hh X₁ h4, zero_mul, mul_zero, sub_zero]
    · rfl

/-- **Two families with disjoint supports do not interact.** -/
theorem effectiveTerms_add_of_disjoint {Y Y' : Finset 𝔼} (hY : Disjoint Y Y')
    (h1 : IsSupportedIn Y T₁) (h2 : IsSupportedIn Y' T₂) :
    effectiveTerms I hJ hh (T₁ + T₂) =
      effectiveTerms I hJ hh T₁ + effectiveTerms I hJ hh T₂ := by
  have key : ∀ {S S' V V' : OpFamily 𝔼 κ}, IsSupportedIn Y S → IsSupportedIn Y' S' →
      IsSupportedIn Y V → IsSupportedIn Y' V' → stepMap I hJ hh (S + S') (V + V') =
        stepMap I hJ hh S V + stepMap I hJ hh S' V' := fun hS hS' hV hV' ↦ by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      stepMap_eq_zero_of_disjoint hJ hh hY hS hV',
      stepMap_eq_zero_of_disjoint hJ hh hY.symm hS' hV, add_zero, zero_add]
  have hlin : ∀ (r r' : ℝ) (T T' : OpFamily 𝔼 κ),
      r • diagonalMap h I (T + T') + r' • creatorMap h I (T + T') =
        (r • diagonalMap h I T + r' • creatorMap h I T) +
          (r • diagonalMap h I T' + r' • creatorMap h I T') := fun r r' T T' ↦ by
    rw [map_add, map_add, smul_add, smul_add]; abel
  have hs : ∀ {X : Finset 𝔼} {T : OpFamily 𝔼 κ} (r r' : ℝ), IsSupportedIn X T →
      IsSupportedIn X (r • diagonalMap h I T + r' • creatorMap h I T) := fun r r' hT ↦
    (hT.diagonalMap.smul r).add (hT.creatorMap.smul r')
  have hsec : ∀ T : OpFamily 𝔼 κ, secondMap I hJ hh T T = stepMap I hJ hh T
      ((1 : ℝ) • diagonalMap h I T + (2⁻¹ : ℝ) • creatorMap h I T) := fun T ↦ by
    rw [secondMap_apply, one_smul]
  have h3 : secondMap I hJ hh (T₁ + T₂) (T₁ + T₂) =
      secondMap I hJ hh T₁ T₁ + secondMap I hJ hh T₂ T₂ := by
    rw [hsec, hsec, hsec, hlin, key h1 h2 (hs _ _ h1) (hs _ _ h2)]
  have hc : ∀ {X : Finset 𝔼} {T : OpFamily 𝔼 κ}, IsSupportedIn X T →
      IsSupportedIn X (secondMap I hJ hh T T) := fun hT ↦ by
    rw [hsec]; exact hT.stepMap hJ hh (hs _ _ hT)
  have hw : ∀ {T : OpFamily 𝔼 κ} {X : Finset 𝔼} (r r' : ℝ), IsSupportedIn X T →
      IsSupportedIn X (stepMap I hJ hh T
        (r • diagonalMap h I T + r' • creatorMap h I T)) := fun r r' hT ↦
    hT.stepMap hJ hh (hs r r' hT)
  simp only [effectiveTerms_eq_words, wordTwo, wordThree, wordFour]
  rw [h3, hlin, hlin, map_add (creatorMap h I), smul_add,
    map_add (creatorMap h I) (secondMap I hJ hh T₁ T₁), smul_add,
    key h1 h2 (h1.creatorMap.smul _) (h2.creatorMap.smul _), key h1 h2 (hs _ _ h1) (hs _ _ h2),
    key h1 h2 (hw _ _ h1) (hw _ _ h2), key h1 h2 (hs _ _ h1) (hs _ _ h2),
    key h1 h2 (hw _ _ h1) (hw _ _ h2),
    key h1 h2 (h1.stepMap hJ hh (hw _ _ h1)) (h2.stepMap hJ hh (hw _ _ h2)),
    key (hc h1) (hc h2) ((hc h1).creatorMap.smul _) ((hc h2).creatorMap.smul _)]
  abel

end PatternGap

end LGT

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectivePair
import LGTLean.Reduction.EffectiveStar
import LGTLean.Reduction.EffectiveWords

/-!
# The effective terms of the second and the third order

The effective terms of `LGTLean/Reduction/FluxTwoSteps.lean` are `F₂ + F₃ + F₄`, by the number of
the couplings. This file separates `F₂ + F₃` (`LGT.PatternGap.lowWords`) from `F₄`.

* `F₄` has the size `3·10⁵ (a/δ)³ a` for couplings of the size `a`
  (`LGT.PatternGap.HasSize.wordFour`).
* If a coupling averages to zero over symmetries that leave two others invariant, a linear function
  of `F₂ + F₃` for a sum of couplings is the sum of its values for the single couplings: there are
  no interactions of pairs before the fourth order (`LGT.PatternGap.lowWords_sum_eq`).
* The expectation of `F₂` in a state without energy is `-‖T y‖²/D`, if `T` excites it to the energy
  `D` (`LGT.PatternGap.expectation_wordTwo`), and that of `F₃` vanishes, if the effective terms do
  not depend on the sign of `T` (`LGT.PatternGap.wordThree_eq_zero`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T V : OpFamily 𝔼 κ} {t : ι → OpFamily 𝔼 κ} {L : OpFamily 𝔼 κ →ₗ[ℝ] ℝ} {y : 𝔼 → κ}
  {a b c δ D : ℝ}

/-! ### Sizes -/

theorem HasSize.creatorPair (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hV : HasSize h I J 𝒞 c V a) : HasSize h I J 𝒞 c (PatternGap.creatorPair h I V) (2 * a) := by
  obtain ⟨w, hw, hww⟩ := hV
  refine ⟨fun X ↦ 2 * w X, ⟨creatorPair_mem h𝒞 hw.mem,
    fun X ↦ mul_nonneg zero_le_two (hw.nonneg X), fun X ↦ ?_⟩, hww.const_mul zero_le_two⟩
  have h0 := hasColumn_creatorPart hJ.le (hw.column X)
  have h1 := hasColumn_star (creatorPart_mul_patternCut (h := h) (I := I) (X := X) (T := V X))
    (mul_nonneg (hw.nonneg X) hJ.le) (g := 1) zero_le_one h0
  refine (HasColumn.add h0 h1 fun _ ↦ zero_le_one).mono fun l ↦ ?_
  rw [Pi.one_apply, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J) (hw.nonneg X)]

theorem HasSize.diagonalPair (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hV : HasSize h I J 𝒞 c V a) :
    HasSize h I J 𝒞 c (PatternGap.diagonalPair h I V) (3 * a) := by
  have h1 := hV.add ((hV.creatorPair h𝒞 hJ).smul (-1))
  have h2 : (fun X ↦ V X + (-1 : ℂ) • PatternGap.creatorPair h I V X) =
      PatternGap.diagonalPair h I V := funext fun X ↦ by
    rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  rw [h2, norm_neg, norm_one] at h1
  exact h1.mono le_rfl (by linarith)

/-- **The commutators with the generator of a family.** -/
theorem HasSize.step (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : HasSize h I J 𝒞 c T a)
    (hV : HasSize h I J 𝒞 c V b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) (hc : δ ≤ c) :
    HasSize h I J 𝒞 (c - δ) (commFamily (fluxGenerator I hJ hh T) V) (24 * (a * b / δ)) := by
  obtain ⟨v, hv, hvw⟩ := hT
  obtain ⟨w, hw, hww⟩ := hV
  have ho0 : ∀ X, 0 ≤ 2 * v X := fun X ↦ mul_nonneg zero_le_two (hv.nonneg X)
  have h2 := hw.comm h𝒞.toIsLocalSpace hJ (fluxGenerator_mem h𝒞 hJ hh hv.mem) ho0
    fun X ↦ hasRaise_fluxGenerator h𝒞 hJ hh hv.mem (hasColumn_creatorPart hJ.le (hv.column X))
  have h3 := (hasWeight_commSize (by linarith) hδ ho0 hw.nonneg (hvw.const_mul zero_le_two)
    hww (by positivity) hb).const_mul (r := 6) (by norm_num)
  exact ⟨_, h2, h3.mono h2.nonneg le_rfl (le_of_eq (by ring))⟩

/-- **The size of the terms of the fourth order.** -/
theorem HasSize.wordFour (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : HasSize h I J 𝒞 c T a) (ha : 0 ≤ a) (hδ : 0 < δ)
    (hc : 3 * δ ≤ c) :
    HasSize h I J 𝒞 (c - 3 * δ) (PatternGap.wordFour I hJ hh T T T T)
      (3 * 10 ^ 5 * (a / δ) ^ 3 * a) := by
  have hK := hT.creatorPair h𝒞 hJ
  have hR := hT.diagonalPair h𝒞 hJ
  have h3 : ∀ {V : OpFamily 𝔼 κ} {b : ℝ}, 0 ≤ b → HasSize h I J 𝒞 c V b →
      HasSize h I J 𝒞 (c - 3 * δ) ((commFamily (fluxGenerator I hJ hh T))^[3] V)
        (24 ^ 3 * ((a / δ) ^ 3 * b)) := fun {V b} hb hV ↦ by
    have e1 := hT.step h𝒞 hJ hh hV ha hb hδ (by linarith)
    have e2 := (hT.mono (by linarith : c - δ ≤ c) le_rfl).step h𝒞 hJ hh e1 ha (by positivity) hδ
      (by linarith)
    have e3 := (hT.mono (by linarith : c - δ - δ ≤ c) le_rfl).step h𝒞 hJ hh e2 ha (by positivity) hδ
      (by linarith)
    exact e3.mono (by linarith) (le_of_eq (by field_simp))
  have hA : HasSize h I J 𝒞 (c - δ) (secondTerms I hJ hh T) (96 * (a / δ * a)) := by
    have e1 := hT.step h𝒞 hJ hh hR ha (by positivity) hδ (by linarith)
    have e2 := (hT.step h𝒞 hJ hh hK ha (by positivity) hδ (by linarith)).smul (2⁻¹ : ℂ)
    refine (e1.add e2).mono le_rfl (le_of_eq ?_)
    rw [norm_inv, Complex.norm_ofNat]
    ring
  have hAA := (hA.comm h𝒞 hJ hh hA (by positivity) (by positivity) hδ (by linarith)).smul (2⁻¹ : ℂ)
  have h4 := (((h3 (by positivity) hR).smul (6⁻¹ : ℂ)).add
    ((h3 (by positivity) hK).smul (8⁻¹ : ℂ))).add (hAA.mono (by linarith : c - 3 * δ ≤ _) le_rfl)
  have h5 : PatternGap.wordFour I hJ hh T T T T = fun X ↦
      (6⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[3] (PatternGap.diagonalPair h I T) X +
        (8⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[3] (PatternGap.creatorPair h I T) X +
      (2⁻¹ : ℂ) • commFamily (fluxGenerator I hJ hh (secondTerms I hJ hh T))
        (PatternGap.creatorPair h I (secondTerms I hJ hh T)) X :=
    funext fun X ↦ wordFour_self I hJ hh T X
  rw [h5]
  refine h4.mono le_rfl ?_
  simp only [norm_inv, Complex.norm_ofNat]
  have h6 : (6 : ℝ)⁻¹ * (24 ^ 3 * ((a / δ) ^ 3 * (3 * a))) +
      8⁻¹ * (24 ^ 3 * ((a / δ) ^ 3 * (2 * a))) +
        2⁻¹ * (48 * (96 * (a / δ * a) * (96 * (a / δ * a)) / δ)) = 231552 * ((a / δ) ^ 3 * a) := by
    field_simp; ring
  rw [h6]
  have h7 : 0 ≤ (a / δ) ^ 3 * a := by positivity
  linarith

/-! ### The words of two and three couplings -/

section Low

variable (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)

variable (I) in
/-- **The effective terms of the second and the third order.** -/
def lowWords (T : OpFamily 𝔼 κ) : OpFamily 𝔼 κ := wordTwo I hJ hh T T + wordThree I hJ hh T T T

theorem effectiveTerms_eq_lowWords (T : OpFamily 𝔼 κ) :
    effectiveTerms I hJ hh T = lowWords I hJ hh T + wordFour I hJ hh T T T T :=
  effectiveTerms_eq_words I hJ hh T

theorem lowWords_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hT : ∀ X, T X ∈ 𝒞 X) (X : Finset 𝔼) :
    lowWords I hJ hh T X ∈ 𝒞 X := by
  have hS := fluxGenerator_mem h𝒞 hJ hh hT
  have hK := creatorPair_mem h𝒞 hT
  have hR := diagonalPair_mem h𝒞 hT
  rw [lowWords, Pi.add_apply, wordTwo_self, wordThree_self]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (commFamily_mem h𝒞 hS hK X))
    (Submodule.add_mem _
      (Submodule.smul_mem _ _ (commFamily_mem h𝒞 hS (commFamily_mem h𝒞 hS hR) X))
      (Submodule.smul_mem _ _ (commFamily_mem h𝒞 hS (commFamily_mem h𝒞 hS hK) X)))

theorem IsSupportedIn.lowWords {Y : Finset 𝔼} (hT : IsSupportedIn Y T) :
    IsSupportedIn Y (PatternGap.lowWords I hJ hh T) := by
  have hK : IsSupportedIn Y (PatternGap.creatorMap h I T) := hT.creatorMap
  have hR : IsSupportedIn Y (PatternGap.diagonalMap h I T) := hT.diagonalMap
  exact (hT.stepMap hJ hh (hK.smul _)).add
    (hT.stepMap hJ hh (hT.stepMap hJ hh ((hR.smul _).add (hK.smul _))))

/-- **No interactions before the fourth order**: if every coupling averages to zero over symmetries
that leave two others invariant, only the words with one coupling contribute to the orders two and
three. -/
theorem lowWords_sum_eq [Fintype ι]
    (h3 : ∀ i s, i ∉ s → s.card ≤ 2 → IsAveraged h I L t i s) :
    L (lowWords I hJ hh (∑ i, t i)) = ∑ i, L (lowWords I hJ hh (t i)) := by
  classical
  have two₁ : ∀ i j, i ≠ j → L (wordTwo I hJ hh (t i) (t j)) = 0 := fun i j hij ↦
    (h3 i {j} (by simpa using hij) (by simp)).eq_zero (f := fun T ↦ wordTwo I hJ hh T (t j))
      (fun n g ↦ wordTwo_sum_left hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j (by simp)]
        exact hW.wordTwo_conjFamily hJ hh
  have three₁ : ∀ i j k, i ≠ j → i ≠ k → L (wordThree I hJ hh (t i) (t j) (t k)) = 0 :=
    fun i j k hij hik ↦ (h3 i {j, k} (by simp [hij, hik]) Finset.card_le_two).eq_zero
      (f := fun T ↦ wordThree I hJ hh T (t j) (t k))
      (fun n g ↦ wordThree_sum₁ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j (by simp), ← hs k (by simp)]
        exact hW.wordThree_conjFamily hJ hh
  have three₂ : ∀ i j k, i ≠ j → i ≠ k → L (wordThree I hJ hh (t j) (t i) (t k)) = 0 :=
    fun i j k hij hik ↦ (h3 i {j, k} (by simp [hij, hik]) Finset.card_le_two).eq_zero
      (f := fun T ↦ wordThree I hJ hh (t j) T (t k))
      (fun n g ↦ wordThree_sum₂ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j (by simp), ← hs k (by simp)]
        exact hW.wordThree_conjFamily hJ hh
  have three₃ : ∀ i j k, i ≠ j → i ≠ k → L (wordThree I hJ hh (t j) (t k) (t i)) = 0 :=
    fun i j k hij hik ↦ (h3 i {j, k} (by simp [hij, hik]) Finset.card_le_two).eq_zero
      (f := fun T ↦ wordThree I hJ hh (t j) (t k) T)
      (fun n g ↦ wordThree_sum₃ hJ hh _ g) fun W hW hs ↦ by
        conv_lhs => rw [← hs j (by simp), ← hs k (by simp)]
        exact hW.wordThree_conjFamily hJ hh
  have e2 : L (wordTwo I hJ hh (∑ i, t i) (∑ i, t i)) = ∑ i, L (wordTwo I hJ hh (t i) (t i)) := by
    rw [wordTwo_sum_left]
    simp only [wordTwo_sum_right, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
      (fun j _ hj ↦ two₁ i j (Ne.symm hj)) fun h ↦ absurd (Finset.mem_univ i) h
  have e3 : L (wordThree I hJ hh (∑ i, t i) (∑ i, t i) (∑ i, t i)) =
      ∑ i, L (wordThree I hJ hh (t i) (t i) (t i)) := by
    rw [wordThree_sum₁]
    simp only [wordThree_sum₂]
    simp only [wordThree_sum₃, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun k _ ↦ ?_)
      fun h ↦ absurd (Finset.mem_univ i) h]
    · exact Finset.sum_eq_single i (fun k _ hk ↦ three₃ k i i hk hk)
        fun h ↦ absurd (Finset.mem_univ i) h
    · by_cases hik : i = k
      · subst hik; exact three₂ j i i hj hj
      · exact three₁ i j k (Ne.symm hj) hik
  simp only [lowWords, map_add, Finset.sum_add_distrib, e2, e3]

/-- **The third order vanishes**, if the effective terms do not depend on the sign of the
couplings. -/
theorem wordThree_eq_zero (hL : L (effectiveTerms I hJ hh (-T)) = L (effectiveTerms I hJ hh T)) :
    L (wordThree I hJ hh T T T) = 0 := by
  have h2 : wordTwo I hJ hh (-T) (-T) = wordTwo I hJ hh T T := by
    simp only [wordTwo, map_neg, LinearMap.neg_apply, smul_neg, neg_neg]
  have h3 : wordThree I hJ hh (-T) (-T) (-T) = -wordThree I hJ hh T T T := by
    simp only [wordThree, map_neg, LinearMap.neg_apply, smul_neg, map_add, neg_neg]
    exact (neg_add _ _).symm
  have hs : ∀ S V : OpFamily 𝔼 κ, secondMap I hJ hh (-S) (-V) = secondMap I hJ hh S V :=
    fun S V ↦ by simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have h4 : wordFour I hJ hh (-T) (-T) (-T) (-T) = wordFour I hJ hh T T T T := by
    simp only [wordFour, hs]
    simp only [map_neg, LinearMap.neg_apply, smul_neg, map_add, neg_neg]
  rw [effectiveTerms_eq_words, effectiveTerms_eq_words, h2, h3, h4] at hL
  simp only [map_add, map_neg] at hL
  linarith

/-- **The second order** in a state without energy that `T` excites to the energy `D`. -/
theorem expectation_wordTwo (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hT : ∀ X, T X ∈ 𝒞 X)
    (hy : ∀ b, h b y = 0) (hD : 0 < D) (hE : ∀ x, (∑ X, T X) (ketL2 y) x ≠ 0 →
      labelEnergy (energyLabel h I Finset.univ x) = D) :
    expectation y (wordTwo I hJ hh T T) = -(‖(∑ X, T X) (ketL2 y)‖ ^ 2 / D) := by
  classical
  have hadm : ∀ X, IsAdmissible h I X (T X) := fun X ↦ h𝒞.admissible X _ (hT X)
  set k := (∑ X, T X) (ketL2 y) with hk
  have hS := fluxGenerator_mem h𝒞 hJ hh hT
  have hK := creatorPair_mem h𝒞 hT
  have h1 : (∑ X, fluxGenerator I hJ hh T X) (ketL2 y) = ((D⁻¹ : ℝ) : ℂ) • k := by
    rw [sum_fluxGenerator_ketL2 hy hJ hh hadm, ← hk]
    refine lp.ext (funext fun x ↦ ?_)
    rw [invEnergy_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hx : k x = 0
    · rw [hx, mul_zero, mul_zero]
    · rw [hE x hx]
  have h2 : (∑ X, creatorPair h I T X) (ketL2 y) = k := by
    rw [sum_creatorPair_ketL2 hy hadm, ← hk, sub_eq_self]
    refine lp.ext (funext fun x ↦ ?_)
    rw [patternCut, labelCut_apply]
    split_ifs with h0
    · by_contra h3
      have h4 := hE x h3
      rw [h0, labelEnergy_zero] at h4
      exact hD.ne h4
    · rfl
  have hSs : star (∑ X, fluxGenerator I hJ hh T X) = -∑ X, fluxGenerator I hJ hh T X := by
    rw [star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ star_fluxGenerator hJ hh X
  have hKs : star (∑ X, creatorPair h I T X) = ∑ X, creatorPair h I T X := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [creatorPair, star_add, star_star, add_comm]
  have hw : (∑ X, wordTwo I hJ hh T T X) =
      (2⁻¹ : ℂ) • adMap (∑ X, fluxGenerator I hJ hh T X) (∑ X, creatorPair h I T X) := by
    rw [← sum_commFamily h𝒞.toIsLocalSpace hS hK, Finset.smul_sum]
    exact Finset.sum_congr rfl fun X _ ↦ wordTwo_self I hJ hh T X
  set A := ∑ X, fluxGenerator I hJ hh T X
  set K := ∑ X, creatorPair h I T X
  have h3 : ⟪ketL2 y, A (K (ketL2 y))⟫_ℂ = -((D⁻¹ * ‖k‖ ^ 2 : ℝ) : ℂ) := by
    have h4 : A = -star A := by rw [hSs, neg_neg]
    have h7 : A (K (ketL2 y)) = -(star A (K (ketL2 y))) := by
      nth_rw 1 [h4]
      rfl
    rw [h7, inner_neg_right, ← inner_star_left, h1, h2, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
    push_cast
    simp
  have h5 : ⟪ketL2 y, K (A (ketL2 y))⟫_ℂ = ((D⁻¹ * ‖k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hKs, ← inner_star_left, h1, h2, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [expectation_eq_inner, hw, _root_.smul_apply, inner_smul_right, adMap_apply, Ring.lie_def,
    _root_.sub_apply, inner_sub_right]
  change ((2⁻¹ : ℂ) * (⟪ketL2 y, A (K (ketL2 y))⟫_ℂ - ⟪ketL2 y, K (A (ketL2 y))⟫_ℂ)).re = _
  rw [h3, h5]
  have h6 : (2⁻¹ : ℂ) * (-((D⁻¹ * ‖k‖ ^ 2 : ℝ) : ℂ) - ((D⁻¹ * ‖k‖ ^ 2 : ℝ) : ℂ)) =
      ((-(‖k‖ ^ 2 / D) : ℝ) : ℂ) := by push_cast; ring
  rw [h6, Complex.ofReal_re]

end Low

end PatternGap

end LGT

end

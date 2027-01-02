/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FactorClusters

/-!
# A boundary that is explored from outside

Random sets of open elements with a factor `f` (`LGT.FactorClusters`), and two sets of
probabilities `p ≤ p'`. For every set `O` of open elements let `T O` be a set of elements that is
found by an exploration: closing open elements outside of `T O` does not change it. Let the factor
split at the boundary of `T O`,
`f O f ∅ = f (O \ T O) f (O ∩ T O)`,
and let `p = p'` outside of `T O`, for all `O`.

* `LGT.FactorClusters.mean_sdiff_le_of_exploration`: **what is seen of the elements that are not
  explored is dominated by the law with the probabilities `p`.**
* `LGT.FactorClusters.mean_le_add_of_exploration`: **the mean of an increasing function
  `0 ≤ F ≤ 1` for `p'` exceeds that for `p` by at most the probability that `F` sees the explored
  part.**

*Proof.* Given the explored set `T` and the open elements in it, the open elements outside of `T`
have the law of independent elements with the factor `f`, on the condition that the exploration
ends with `T`. This condition is decreasing, and the inequality of Holley applies.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.FactorClusters

open SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E] {f : ClusterFactor E} {p p' : E → ℝ}

/-- The sum over the sets with a given explored part. -/
theorem sum_explored_eq {T₀ ω : Finset E} (hω : ω ⊆ T₀) (P : Finset E → Prop) [DecidablePred P]
    (hf : ∀ O, P O → O ∩ T₀ = ω → f O * f ∅ = f (O \ T₀) * f ω) (G : Finset E → ℝ) :
    ∑ O with P O ∧ O ∩ T₀ = ω, G (O \ T₀) * weight f p' O =
      (∏ e ∈ T₀, if e ∈ ω then p' e else 1 - p' e) * (f ω / f ∅) *
        ∑ X, G X * ((if P (X \ T₀ ∪ ω) then 1 else 0) * weight f (outerValues T₀ᶜ p' ∅) X) := by
  have h0 : ∀ X : Finset E, ¬Disjoint X T₀ → weight f (outerValues T₀ᶜ p' ∅) X = 0 :=
    fun X hX ↦ by
      obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 hX
      rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul]
      simp [outerValues, he, he']
  have h1 : ∀ X : Finset E, Disjoint X T₀ → X \ T₀ = X := fun X h ↦ sdiff_eq_self_of_disjoint h
  have h2 : ∀ X : Finset E, Disjoint X T₀ → (X ∪ ω) ∩ T₀ = ω ∧ (X ∪ ω) \ T₀ = X := fun X h ↦ by
    constructor
    · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 h, empty_union,
        inter_eq_left.2 hω]
    · rw [union_sdiff_distrib, h1 X h, sdiff_eq_empty_iff_subset.2 hω, union_empty]
  rw [mul_sum, ← sum_filter_of_ne (s := univ) (p := fun X ↦ Disjoint X T₀ ∧ P (X \ T₀ ∪ ω))
    fun X _ hX ↦ ?_]
  swap
  · by_contra h
    refine hX ?_
    by_cases h3 : Disjoint X T₀
    · rw [ite_eq_right fun h4 ↦ h ⟨h3, h4⟩, zero_mul, mul_zero, mul_zero]
    · rw [h0 X h3, mul_zero, mul_zero, mul_zero]
  refine sum_bij' (fun O _ ↦ O \ T₀) (fun X _ ↦ X ∪ ω) (fun O hO ↦ ?_) (fun X hX ↦ ?_)
    (fun O hO ↦ ?_) (fun X hX ↦ ?_) fun O hO ↦ ?_
  · obtain ⟨-, h3, h4⟩ := mem_filter.1 hO
    refine mem_filter.2 ⟨mem_univ _, sdiff_disjoint, ?_⟩
    rwa [h1 _ sdiff_disjoint, ← h4, sdiff_union_inter]
  · obtain ⟨-, h3, h4⟩ := mem_filter.1 hX
    rw [h1 X h3] at h4
    exact mem_filter.2 ⟨mem_univ _, h4, (h2 X h3).1⟩
  · rw [← (mem_filter.1 hO).2.2, sdiff_union_inter]
  · exact (h2 X (mem_filter.1 hX).2.1).2
  · obtain ⟨-, h3, h4⟩ := mem_filter.1 hO
    have h5 : (O \ T₀) \ T₀ ∪ ω = O := by
      rw [h1 _ sdiff_disjoint, ← h4, sdiff_union_inter]
    have h6 : bernoulli p' O = (∏ e ∈ T₀, if e ∈ ω then p' e else 1 - p' e) *
        bernoulli (outerValues T₀ᶜ p' ∅) (O \ T₀) := by
      rw [bernoulli, bernoulli, ← prod_mul_prod_compl T₀, ← prod_mul_prod_compl T₀ (fun e ↦
        if e ∈ O \ T₀ then outerValues T₀ᶜ p' ∅ e else 1 - outerValues T₀ᶜ p' ∅ e)]
      rw [prod_eq_one (s := T₀) (f := fun e ↦ if e ∈ O \ T₀ then outerValues T₀ᶜ p' ∅ e else
        1 - outerValues T₀ᶜ p' ∅ e) fun e he ↦ by simp [outerValues, he], one_mul]
      refine congrArg₂ (· * ·) (prod_congr rfl fun e he ↦ ?_) (prod_congr rfl fun e he ↦ ?_)
      · have : e ∈ O ↔ e ∈ ω := by rw [← h4, mem_inter]; exact (and_iff_left he).symm
        simp only [this]
      · have he' := mem_compl.1 he
        simp [outerValues, he']
    have h7 : f O = f ω / f ∅ * f (O \ T₀) := by
      rw [div_mul_eq_mul_div, eq_div_iff (f.pos ∅).ne', hf O h3 h4, mul_comm]
    rw [h5, ite_eq_left h3, weight, weight, h6, h7]
    ring

variable {T : Finset E → Finset E} {F : Finset E → ℝ}

/-- **The elements that are not explored** are dominated by the law with the probabilities `p`.
See the module docstring. -/
theorem mean_sdiff_le_of_exploration (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1)
    (hpp : ∀ e, p e ≤ p' e) (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F)
    (hT : ∀ O A, O ∩ T O ⊆ A → A ⊆ O → T A = T O)
    (hf : ∀ O, f O * f ∅ = f (O \ T O) * f (O ∩ T O)) (hpT : ∀ O, ∀ e ∉ T O, p' e = p e) :
    mean f p' (fun O ↦ F (O \ T O)) ≤ mean f p F := by
  classical
  have hp1' := fun e ↦ (hpp e).trans (hp1 e)
  have hp' := fun e ↦ (hp e).trans (hpp e)
  have hZ := sum_weight_pos_of_mem (f := f) hp hp1'
  set M := mean f p F with hM
  rw [mean, div_le_iff₀ (sum_weight_pos_of_mem hp' hp1), mul_sum]
  rw [← sum_fiberwise univ (fun O ↦ (T O, O ∩ T O)) fun O ↦ F (O \ T O) * weight f p' O,
    ← sum_fiberwise univ (fun O ↦ (T O, O ∩ T O)) fun O ↦ M * weight f p' O]
  refine sum_le_sum fun k _ ↦ ?_
  rcases (univ.filter fun O ↦ (T O, O ∩ T O) = k).eq_empty_or_nonempty with h | ⟨O₀, hO₀⟩
  · rw [h, sum_empty, sum_empty]
  obtain ⟨T₀, ω⟩ := k
  obtain ⟨hT₀, hω⟩ := Prod.mk.inj (mem_filter.1 hO₀).2
  have hωT : ω ⊆ T₀ := by rw [← hω, ← hT₀]; exact inter_subset_right
  have hset : (univ.filter fun O ↦ (T O, O ∩ T O) = (T₀, ω)) =
      univ.filter fun O ↦ T O = T₀ ∧ O ∩ T₀ = ω := filter_congr fun O _ ↦ by
    rw [Prod.mk.injEq]
    exact and_congr_right fun h ↦ by rw [h]
  have hf' : ∀ O, T O = T₀ → O ∩ T₀ = ω → f O * f ∅ = f (O \ T₀) * f ω := fun O h h' ↦ by
    have := hf O
    rwa [h, h'] at this
  rw [hset, sum_congr rfl fun O hO ↦ by rw [(mem_filter.1 hO).2.1],
    sum_explored_eq hωT (fun O ↦ T O = T₀) hf' F,
    sum_explored_eq hωT (fun O ↦ T O = T₀) hf' fun _ ↦ M]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_nonneg fun e _ ↦ by
    split_ifs
    exacts [hp' e, sub_nonneg.2 (hp1 e)]) (div_nonneg (f.nonneg _) (f.nonneg _)))
  set N : Finset E → ℝ := fun X ↦ if T (X \ T₀ ∪ ω) = T₀ then 1 else 0 with hN
  have hNa : Antitone N := fun X Y hXY ↦ by
    simp only [hN]
    by_cases h : T (Y \ T₀ ∪ ω) = T₀
    · have h1 : T (X \ T₀ ∪ ω) = T (Y \ T₀ ∪ ω) := by
        refine hT _ _ ?_ (union_subset_union_left (sdiff_subset_sdiff hXY subset_rfl))
        rw [h, union_inter_distrib_right, sdiff_inter_self, empty_union]
        exact inter_subset_left.trans subset_union_right
      rw [ite_eq_left h, ite_eq_left (h1.trans h)]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  have h1 := sum_mul_le_of_values (f := f) (p := outerValues T₀ᶜ p' ∅) (p' := p) (R := ∅) (η := ∅)
    (η' := ∅) (outerValues_nonneg _ hp' _) hp1' (fun e ↦ by
      by_cases he : e ∈ T₀
      · simp [outerValues, he, hp e]
      · have := hpT O₀ e (by rwa [hT₀])
        simp [outerValues, he, this]) subset_rfl hF0 hF (N := N) (fun X ↦ by
          simp only [hN]; split_ifs <;> norm_num) hNa
  simp only [valuesOn, inter_empty, ite_true, one_mul] at h1
  rw [← mul_sum, hM, mean, div_mul_eq_mul_div, le_div_iff₀ hZ]
  refine h1.trans (le_of_eq (mul_comm _ _))

open scoped Classical in
/-- **The influence of a boundary is at most the probability that the exploration reaches `F`.**
See the module docstring. -/
theorem mean_le_add_of_exploration (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1)
    (hpp : ∀ e, p e ≤ p' e) (hF0 : ∀ O, 0 ≤ F O) (hF1 : ∀ O, F O ≤ 1) (hF : Monotone F)
    (hT : ∀ O A, O ∩ T O ⊆ A → A ⊆ O → T A = T O)
    (hf : ∀ O, f O * f ∅ = f (O \ T O) * f (O ∩ T O)) (hpT : ∀ O, ∀ e ∉ T O, p' e = p e)
    {near : Finset E → Prop} (hnear : ∀ O, ¬near O → F O = F (O \ T O)) :
    mean f p' F ≤ mean f p F + mean f p' fun O ↦ if near O then 1 else 0 := by
  have hp' := fun e ↦ (hp e).trans (hpp e)
  refine le_trans ?_ (add_le_add_left (mean_sdiff_le_of_exploration hp hp1 hpp hF0 hF hT hf hpT) _)
  rw [← mean_add]
  refine mean_mono hp' hp1 fun O ↦ ?_
  by_cases h : near O
  · rw [ite_eq_left h]; linarith [hF1 O, hF0 (O \ T O)]
  · rw [ite_eq_right h, add_zero, hnear O h]

end LGT.FactorClusters

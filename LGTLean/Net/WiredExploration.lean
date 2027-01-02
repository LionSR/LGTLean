/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FreeBox

/-!
# Explorations that end with a wired boundary

Two laws of random clusters on the same elements: one for the subgroup `D` and the subgroups `K e`,
and one for `D' ≤ D` and `K' e`, for example the one with a wired boundary. For every configuration
`O` let `R O` be a set of elements, the *revealed* ones, and `P O` an increasing event, such that
these are the same for all `O'` that agree with `O` on `R O` and satisfy `P O`. Call `O` good if,
given the revealed elements, the law of the others is the one for a subgroup `D'' ≤ D'` that ignores
them. That is the case if the subgroup of the spins that fit the revealed elements is the product
of `D''` and a factor that no other element constrains.

* `LGT.RandomCluster.mean_le_add_of_exploration`: **for an increasing function `0 ≤ f' ≤ 1` the mean
  for `D'` is at most the mean of `f` for `D` plus the probability for `D` that `O` is not good**,
  if for a good `O`, given what is revealed, `f' ≤ F ≤ f` for an increasing function `F` of the
  elements that are not revealed.

The information `P O` on the elements that are not revealed does no harm, by the positive
association. So the two means are close if the exploration in the law for `D` alone is good with a
high probability. No coupling of the two laws is used.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.DecisionTree

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {E : Type*} [Fintype E] [DecidableEq E] {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢]
  {K K' : E → Subgroup 𝒢} {D D' : Subgroup 𝒢} {a : E → ℝ}

open scoped Classical in
/-- The configurations with given elements in `W`. -/
theorem sum_fiber_eq (W O₀ : Finset E) (F : Finset E → ℝ) :
    ∑ O ∈ univ.filter (fun O ↦ O ∩ W = O₀ ∩ W), F O =
      ∑ I : Finset (Wᶜ : Finset E), F (O₀ ∩ W ∪ ofBox I) := by
  symm
  refine sum_bij' (fun I _ ↦ O₀ ∩ W ∪ ofBox I)
    (fun O _ ↦ univ.filter fun e : (Wᶜ : Finset E) ↦ (e : E) ∈ O) (fun I _ ↦ ?_)
      (fun _ _ ↦ mem_univ _) (fun I _ ↦ ?_) (fun O hO ↦ ?_) fun _ _ ↦ rfl
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    ext e
    simp only [mem_inter, mem_union, mem_ofBox, mem_compl]
    tauto
  · ext e
    have he : (e : E) ∉ W := mem_compl.1 e.2
    simp [mem_ofBox, he]
  · have h := (mem_filter.1 hO).2
    ext e
    have h1 := Finset.ext_iff.1 h e
    simp only [mem_inter, mem_union, mem_ofBox, mem_filter, mem_univ, true_and, mem_compl,
      exists_prop] at h1 ⊢
    tauto

/-- Given the revealed elements, the mean is at least that for the smaller subgroup. -/
theorem mul_sum_given_le (ha : ∀ e, 0 < a e) {f : Finset E → ℝ} (hf : Monotone f)
    {O J : Finset E} (hO : Disjoint O J) (hfJ : ∀ O₁, f O₁ = f (O₁ ∩ J)) {D'' N : Subgroup 𝒢}
    (h2 : D'' ≤ D') (h3 : ∀ e ∉ J, D'' ≤ K' e) (h4 : ∀ e ∈ J, K' e = K e)
    (h5 : D'' ⊔ N = comp K D O) (h6 : Disjoint D'' N) (h7 : ∀ e ∈ J, N ≤ K e) :
    mean (weight K' a D') f * ∑ I : Finset J, weight K a D (O ∪ ofBox I) ≤
      ∑ I : Finset J, f (O ∪ ofBox I) * weight K a D (O ∪ ofBox I) := by
  have h8 : (fun e : J ↦ K' e) = fun e : J ↦ K e := funext fun e ↦ h4 e e.property
  have h9 := mean_le_boxMean (K := K') (D := D') (D' := D'') (J := J) ha h2 h3 hf hfJ
  rw [boxMean, h8, ← mean_eq_of_free_factor h5 h6 fun e : J ↦ h7 e e.property] at h9
  have h10 : ∀ I : Finset J, f (O ∪ ofBox I) = f (ofBox I) := fun I ↦ by
    rw [hfJ, hfJ (ofBox I)]
    congr 1
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hO, empty_union]
  have h11 : 0 < ∑ I, weight (fun e : J ↦ K e) (fun e : J ↦ a e) (comp K D O) I :=
    sum_pos (fun I _ ↦ weight_pos (K := fun e : J ↦ K e) (a := fun e : J ↦ a e)
      (fun e ↦ ha e) I) univ_nonempty
  generalize mean (weight K' a D') f = m at h9 ⊢
  rw [mean, le_div_iff₀ h11] at h9
  simp only [h10, weight_union hO, ← mul_sum, mul_left_comm _ (∏ e ∈ O, a e)]
  exact mul_le_mul_of_nonneg_left h9 (prod_nonneg fun e _ ↦ (ha e).le)

/-- Given the revealed elements and an increasing event for the others, the mean is at least that
for the smaller subgroup. -/
theorem mul_sum_given_event_le (ha : ∀ e, 0 < a e) {f : Finset E → ℝ} (hf : Monotone f)
    {O J : Finset E} {m : ℝ} (hm : m * ∑ I : Finset J, weight K a D (O ∪ ofBox I) ≤
      ∑ I : Finset J, f (O ∪ ofBox I) * weight K a D (O ∪ ofBox I)) (hO : Disjoint O J)
    {p : Finset E → ℝ} (hp : Monotone p) (hp0 : ∀ O, 0 ≤ p O) :
    m * ∑ I : Finset J, p (O ∪ ofBox I) * weight K a D (O ∪ ofBox I) ≤
      ∑ I : Finset J, f (O ∪ ofBox I) * p (O ∪ ofBox I) * weight K a D (O ∪ ofBox I) := by
  set c := ∏ e ∈ O, a e with hc
  have hc0 : 0 < c := prod_pos fun e _ ↦ ha e
  set μ : Finset J → ℝ := weight (fun e : J ↦ K e) (fun e : J ↦ a e) (comp K D O) with hμ
  have hμ0 : ∀ I, 0 < μ I := fun I ↦
    weight_pos (K := fun e : J ↦ K e) (a := fun e : J ↦ a e) (fun e ↦ ha e) I
  have hZ : 0 < ∑ I, μ I := sum_pos (fun I _ ↦ hμ0 I) univ_nonempty
  have hw : ∀ I : Finset J, weight K a D (O ∪ ofBox I) = c * μ I := fun I ↦ weight_union hO I
  have hmo : ∀ {h : Finset E → ℝ}, Monotone h → Monotone fun I : Finset J ↦ h (O ∪ ofBox I) :=
    fun hh I I' h ↦ hh (union_subset_union_right (ofBox_mono h))
  have h1 := cov_nonneg (isMonotoneWeight_weight (fun e : J ↦ K e) (comp K D O)
    (a := fun e : J ↦ a e) fun e ↦ ha e) (hmo hf) (hmo hp)
  rw [cov, sub_nonneg, mean, mean, mean, ← hμ, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
    at h1
  simp only [hw, mul_left_comm _ c, ← mul_sum] at hm ⊢
  have h2 : m * ∑ I, μ I ≤ ∑ I : Finset J, f (O ∪ ofBox I) * μ I := le_of_mul_le_mul_left hm hc0
  refine mul_le_mul_of_nonneg_left ?_ hc0.le
  have h3 : 0 ≤ ∑ I : Finset J, p (O ∪ ofBox I) * μ I :=
    sum_nonneg fun I _ ↦ mul_nonneg (hp0 _) (hμ0 I).le
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  refine le_of_mul_le_mul_right (a := (∑ I, μ I) * ∑ I, μ I) ?_ (mul_pos hZ hZ)
  nlinarith [mul_le_mul_of_nonneg_right h4 hZ.le]

open scoped Classical in
/-- **The contribution of successful explorations.** The factor on the left
is retained for use with restricted ensembles. -/
theorem mean_mul_good_le_of_exploration (ha : ∀ e, 0 < a e) {f f' : Finset E → ℝ}
    (h0 : ∀ O, 0 ≤ f O) {R : Finset E → Finset E}
    {P : Finset E → Finset E → Prop} {Good : Finset E → Prop} (hself : ∀ O, P O O)
    (hmono : ∀ O O₁ O₂, O₁ ⊆ O₂ → P O O₁ → P O O₂)
    (hR : ∀ O O', O' ∩ R O = O ∩ R O → P O O' → R O' = R O ∧ P O' = P O ∧ (Good O' ↔ Good O))
    (hgood : ∀ O, Good O → ∃ (D'' N : Subgroup 𝒢) (F : Finset E → ℝ), D'' ≤ D' ∧
      (∀ e ∈ R O, D'' ≤ K' e) ∧ (∀ e ∉ R O, K' e = K e) ∧ D'' ⊔ N = comp K D (O ∩ R O) ∧
        Disjoint D'' N ∧ (∀ e ∉ R O, N ≤ K e) ∧ Monotone F ∧ (∀ O₁, F O₁ = F (O₁ \ R O)) ∧
          (∀ O₁, f' O₁ ≤ F O₁) ∧ ∀ O₁, O₁ ∩ R O = O ∩ R O → P O O₁ → F O₁ ≤ f O₁) :
    mean (weight K' a D') f' * mean (weight K a D) (fun O ↦ if Good O then 1 else 0) ≤
      mean (weight K a D) f := by
  set m := mean (weight K' a D') f' with hm
  have hZ : 0 < ∑ O, weight K a D O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  -- one fibre
  have key : ∀ O₀, m * ∑ O ∈ univ.filter (fun O ↦ O ∩ R O₀ = O₀ ∩ R O₀ ∧ P O₀ O),
      (if Good O then 1 else 0) * weight K a D O ≤
        ∑ O ∈ univ.filter (fun O ↦ O ∩ R O₀ = O₀ ∩ R O₀ ∧ P O₀ O), f O * weight K a D O :=
    fun O₀ ↦ by
      by_cases hG : Good O₀
      · obtain ⟨D'', N, F, h2, h3, h4, h5, h6, h7, hF, h8, h9, h10⟩ := hgood O₀ hG
        have hdis : Disjoint (O₀ ∩ R O₀) (R O₀)ᶜ := disjoint_left.2 fun e he he' ↦
          mem_compl.1 he' (mem_inter.1 he).2
        have h11 := mul_sum_given_le (K := K) (K' := K') (D := D) (D' := D') ha hF hdis
          (fun O₁ ↦ by rw [h8 O₁, sdiff_eq_inter_compl]) h2
          (fun e he ↦ h3 e (by simpa using he)) (fun e he ↦ h4 e (mem_compl.1 he)) h5 h6
          fun e he ↦ h7 e (mem_compl.1 he)
        have h12 : m ≤ mean (weight K' a D') F := mean_mono (weight_pos ha) h9
        have h13 := mul_sum_given_event_le ha hF ((mul_le_mul_of_nonneg_right h12
          (sum_nonneg fun I _ ↦ (weight_pos ha _).le)).trans h11) hdis
          (p := fun O ↦ if P O₀ O then 1 else 0) (fun O₁ O₂ h ↦ by
            by_cases hP : P O₀ O₁
            · simp [hP, hmono O₀ O₁ O₂ h hP]
            · simp only [ite_eq_right hP]
              split_ifs <;> norm_num) fun O ↦ by split_ifs <;> norm_num
        rw [← sum_fiber_eq (R O₀) O₀ fun O ↦ (if P O₀ O then 1 else 0) * weight K a D O,
          ← sum_fiber_eq (R O₀) O₀ fun O ↦ F O * (if P O₀ O then 1 else 0) * weight K a D O] at h13
        rw [← filter_filter, sum_filter (p := P O₀), sum_filter (p := P O₀)]
        refine (le_of_eq ?_).trans (h13.trans (sum_le_sum fun O hO ↦ ?_))
        · congr 1
          refine sum_congr rfl fun O hO ↦ ?_
          split_ifs with hP hg
          · rfl
          · exact absurd ((hR O₀ O (mem_filter.1 hO).2 hP).2.2.2 hG) hg
          · rw [zero_mul]
        · split_ifs with hP
          · rw [mul_one]
            exact mul_le_mul_of_nonneg_right (h10 O (mem_filter.1 hO).2 hP) (weight_pos ha O).le
          · rw [mul_zero, zero_mul]
      · rw [sum_eq_zero fun O hO ↦ by
          rw [ite_eq_right fun h ↦ hG ((hR O₀ O (mem_filter.1 hO).2.1
            (mem_filter.1 hO).2.2).2.2.1 h), zero_mul], mul_zero]
        exact sum_nonneg fun O _ ↦ mul_nonneg (h0 O) (weight_pos ha O).le
  -- all fibres
  set g : Finset E → Finset E × Finset E × (Finset E → Prop) := fun O ↦ (R O, O ∩ R O, P O) with hg
  have hfib : ∀ O₀, univ.filter (fun O ↦ g O = g O₀) =
      univ.filter fun O ↦ O ∩ R O₀ = O₀ ∩ R O₀ ∧ P O₀ O := fun O₀ ↦ by
    refine filter_congr fun O _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h2 : R O = R O₀ := congrArg Prod.fst h
      have h3 : O ∩ R O = O₀ ∩ R O₀ := congrArg (fun p ↦ p.2.1) h
      have h4 : P O = P O₀ := congrArg (fun p ↦ p.2.2) h
      rw [h2] at h3
      exact ⟨h3, h4 ▸ hself O⟩
    · obtain ⟨h2, h3, -⟩ := hR O₀ O h.1 h.2
      exact Prod.ext h2 (Prod.ext (by change O ∩ R O = _; rw [h2, h.1]) h3)
  have htot : m * ∑ O, (if Good O then 1 else 0) * weight K a D O ≤ ∑ O, f O * weight K a D O := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image g) (g := g)
        (fun O _ ↦ mem_image_of_mem g (mem_univ O)),
      ← sum_fiberwise_of_maps_to (s := univ) (t := univ.image g) (g := g)
        (fun O _ ↦ mem_image_of_mem g (mem_univ O)), mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨O₀, -, rfl⟩ := mem_image.1 hp
    rw [hfib]
    exact key O₀
  rw [mean, mean, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ]
  exact htot

open scoped Classical in
/-- **The mean for a smaller subgroup from an exploration.** See the module docstring. -/
theorem mean_le_add_of_exploration (ha : ∀ e, 0 < a e) {f f' : Finset E → ℝ}
    (h0 : ∀ O, 0 ≤ f O) (h1 : ∀ O, f' O ≤ 1) {R : Finset E → Finset E}
    {P : Finset E → Finset E → Prop} {Good : Finset E → Prop} (hself : ∀ O, P O O)
    (hmono : ∀ O O₁ O₂, O₁ ⊆ O₂ → P O O₁ → P O O₂)
    (hR : ∀ O O', O' ∩ R O = O ∩ R O → P O O' → R O' = R O ∧ P O' = P O ∧ (Good O' ↔ Good O))
    (hgood : ∀ O, Good O → ∃ (D'' N : Subgroup 𝒢) (F : Finset E → ℝ), D'' ≤ D' ∧
      (∀ e ∈ R O, D'' ≤ K' e) ∧ (∀ e ∉ R O, K' e = K e) ∧ D'' ⊔ N = comp K D (O ∩ R O) ∧
        Disjoint D'' N ∧ (∀ e ∉ R O, N ≤ K e) ∧ Monotone F ∧ (∀ O₁, F O₁ = F (O₁ \ R O)) ∧
          (∀ O₁, f' O₁ ≤ F O₁) ∧ ∀ O₁, O₁ ∩ R O = O ∩ R O → P O O₁ → F O₁ ≤ f O₁) :
    mean (weight K' a D') f' ≤
      mean (weight K a D) f + mean (weight K a D) fun O ↦ if Good O then 0 else 1 := by
  set m := mean (weight K' a D') f' with hm
  have hZ : 0 < ∑ O, weight K a D O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  have hZ' : 0 < ∑ O, weight K' a D' O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  have hm1 : m ≤ 1 := by
    rw [hm, mean, div_le_one hZ']
    exact sum_le_sum fun O _ ↦ mul_le_of_le_one_left (weight_pos ha O).le (h1 O)
  have htot := mean_mul_good_le_of_exploration ha h0 hself hmono hR hgood
  rw [← hm, mean, mean, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ] at htot
  have hsplit : ∑ O, (if Good O then (1 : ℝ) else 0) * weight K a D O +
      ∑ O, (if Good O then (0 : ℝ) else 1) * weight K a D O = ∑ O, weight K a D O := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun O _ ↦ by split_ifs <;> ring
  have hbad : 0 ≤ ∑ O, (if Good O then (0 : ℝ) else 1) * weight K a D O :=
    sum_nonneg fun O _ ↦ mul_nonneg (by split_ifs <;> norm_num) (weight_pos ha O).le
  rw [mean, mean, ← add_div, le_div_iff₀ hZ]
  nlinarith [mul_le_of_le_one_left hbad hm1]

end LGT.RandomCluster

end

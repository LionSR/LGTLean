/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FreeBadDecay

/-!
# Cutting a system into free boxes

Random clusters as in `LGTLean/Net/FreeBox.lean`, and a set `J` of bonds. The bonds outside of `J`
are the *walls*. If the walls are removed, the system consists of `J` with a free boundary.

* `LGT.RandomCluster.sum_mean_cut_le`: **removing the walls changes the sum of the means of local
  increasing functions little, if the couplings change a little**: the sum at `t₁` is at most that
  without the walls at `t₂` plus `k W log Q / (t₂ - t₁)`, where `W` is the mean number of the open
  bonds in the walls. If the walls cut a torus into boxes of side `N`, `W` is of the order of the
  volume divided by `N`, and the number of the functions is of the order of the volume.
* `LGT.RandomCluster.mean_card_le`: the mean number of the open bonds in a set is at most the sum of
  their odds.
* `LGT.BadChains.freeBox_eq_of_separated`: **boxes with a free boundary that have no common vertex
  are independent**; so an event in one of them does not see the others.

No boundary has to be wired, and its cost is not computed: given the open bonds of the walls, each
of them is one constraint. This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {J : Finset E}

/-- Every element of `O` costs at most the factor `Q`. -/
theorem card_comp_le_pow {Q : ℕ} (hidx : ∀ e, (K e).index ≤ Q) (O I : Finset E) :
    Nat.card (comp K D I) ≤ Q ^ #O * Nat.card (comp K D (O ∪ I)) := by
  induction O using Finset.induction_on with
  | empty => simp
  | insert e O he ih =>
    rw [card_insert_of_notMem he, pow_succ, mul_assoc, insert_union]
    exact ih.trans (Nat.mul_le_mul_left _ (card_comp_le hidx e _))

theorem comp_ofBox (I : Finset J) : comp (fun e : J ↦ K e) D I = comp K D (ofBox I) := by
  ext g
  simp only [mem_comp]
  refine and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h e he ↦
    h e (mem_ofBox.2 ⟨e.property, he⟩)⟩
  obtain ⟨h3, h4⟩ := mem_ofBox.1 he
  exact h ⟨e, h3⟩ h4

theorem comp_comp (O I : Finset E) : comp K (comp K D O) I = comp K D (O ∪ I) := by
  ext g
  simp only [mem_comp, mem_union]
  exact ⟨fun h ↦ ⟨h.1.1, fun e he ↦ he.elim (h.1.2 e) (h.2 e)⟩,
    fun h ↦ ⟨⟨h.1, fun e he ↦ h.2 e (.inl he)⟩, fun e he ↦ h.2 e (.inr he)⟩⟩

/-- Removing the walls, given their open bonds `O`. -/
theorem sum_given_le {w : E → ℝ} (hw : ∀ e, 0 < w e) {Q : ℕ} (hQ : 1 ≤ Q)
    (hidx : ∀ e, (K e).index ≤ Q) {t₁ t₂ : ℝ} (ht : t₁ < t₂) {ι : Type*} (Y : Finset ι)
    {f : ι → Finset E → ℝ} (hf : ∀ y ∈ Y, Monotone (f y)) (h0 : ∀ y ∈ Y, ∀ O, 0 ≤ f y O)
    (h1 : ∀ y ∈ Y, ∀ O, f y O ≤ 1) {B : ι → Finset E}
    (hB : ∀ y ∈ Y, ∀ O, f y O = f y (O ∩ B y)) {k : ℕ}
    (hk : ∀ e, #(Y.filter fun y ↦ e ∈ B y) ≤ k) (O : Finset E) :
    ∑ y ∈ Y, boxMean K (comp K D O) (expOdds w t₁) J (f y) ≤
      ∑ y ∈ Y, boxMean K D (expOdds w t₂) J (f y) + k * (#O * Real.log Q / (t₂ - t₁)) := by
  classical
  have h2 := sum_mean_le_add (K := fun e : J ↦ K e) (D := D) (D' := comp K D O)
    (w := fun e : J ↦ w e) (fun e ↦ hw e) (fun g hg ↦ (mem_comp.1 hg).1) (F := ∅) (C := #O) hQ
    (fun I ↦ by
      rw [empty_sdiff, card_empty, add_zero, comp_ofBox, comp_ofBox, comp_comp]
      exact card_comp_le_pow hidx O _) (y₀ := 0) ht (by simp [mean]) Y
    (f := fun y I ↦ f y (ofBox I)) (fun y hy I I' h ↦ hf y hy (ofBox_mono h))
    (fun y hy I ↦ h0 y hy _) (fun y hy I ↦ h1 y hy _)
    (B := fun y ↦ univ.filter fun e : J ↦ (e : E) ∈ B y) (fun y hy I ↦ by
      rw [hB y hy, hB y hy (ofBox (I ∩ _))]
      congr 1
      ext e
      simp only [mem_inter, mem_ofBox, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨h3, h4⟩, h5⟩ ↦ ⟨⟨h3, h4, h5⟩, h5⟩, fun ⟨⟨h3, h4, _⟩, h5⟩ ↦ ⟨⟨h3, h4⟩, h5⟩⟩)
    (k := k) fun e ↦ by simpa using hk e
  rw [add_zero] at h2
  exact h2

/-- **Removing the walls.** See the module docstring. -/
theorem sum_mean_cut_le {w : E → ℝ} (hw : ∀ e, 0 < w e) {Q : ℕ} (hQ : 1 ≤ Q)
    (hidx : ∀ e, (K e).index ≤ Q) {t₁ t₂ : ℝ} (ht : t₁ < t₂) {ι : Type*} (Y : Finset ι)
    {f : ι → Finset E → ℝ} (hf : ∀ y ∈ Y, Monotone (f y)) (h0 : ∀ y ∈ Y, ∀ O, 0 ≤ f y O)
    (h1 : ∀ y ∈ Y, ∀ O, f y O ≤ 1) {B : ι → Finset E} (hBJ : ∀ y ∈ Y, B y ⊆ J)
    (hB : ∀ y ∈ Y, ∀ O, f y O = f y (O ∩ B y)) {k : ℕ}
    (hk : ∀ e, #(Y.filter fun y ↦ e ∈ B y) ≤ k) :
    ∑ y ∈ Y, mean (weight K (expOdds w t₁) D) (f y) ≤
      ∑ y ∈ Y, boxMean K D (expOdds w t₂) J (f y) +
        k * (mean (weight K (expOdds w t₁) D) (fun O ↦ (#(O \ J) : ℝ)) * Real.log Q /
          (t₂ - t₁)) := by
  have ha := expOdds_pos hw t₁
  set μ := weight K (expOdds w t₁) D with hμ
  set S := ∑ y ∈ Y, boxMean K D (expOdds w t₂) J (f y) with hS
  set c := Real.log Q / (t₂ - t₁) with hc
  have hZ : 0 < ∑ O, μ O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  -- given the walls
  have hgiven : ∀ O ∈ Jᶜ.powerset, ∑ I : Finset J, (∑ y ∈ Y, f y (O ∪ ofBox I)) * μ (O ∪ ofBox I) ≤
      ∑ I : Finset J, (S + k * (#((O ∪ ofBox I) \ J) * c)) * μ (O ∪ ofBox I) := fun O hO ↦ by
    have hOJ : Disjoint O J := disjoint_left.2 fun e he ↦ mem_compl.1 (mem_powerset.1 hO he)
    have hwall : ∀ I : Finset J, (O ∪ ofBox I) \ J = O := fun I ↦ by
      ext e
      simp only [mem_sdiff, mem_union, mem_ofBox]
      exact ⟨fun h ↦ h.1.resolve_right fun h3 ↦ h.2 h3.1,
        fun h ↦ ⟨.inl h, disjoint_left.1 hOJ h⟩⟩
    have hloc : ∀ y ∈ Y, ∀ I : Finset J, f y (O ∪ ofBox I) = f y (ofBox I) := fun y hy I ↦ by
      rw [hB y hy, hB y hy (ofBox I), union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.1 (hOJ.mono_right (hBJ y hy)), empty_union]
    have hZ' : 0 < ∑ I : Finset J, weight (fun e : J ↦ K e) (fun e : J ↦ expOdds w t₁ e)
      (comp K D O) I := sum_pos (fun I _ ↦ weight_pos (fun e : J ↦ ha e) I) univ_nonempty
    have h3 : 0 < ∏ e ∈ O, expOdds w t₁ e := prod_pos fun e _ ↦ ha e
    have h4 := sum_given_le (D := D) (J := J) hw hQ hidx ht Y hf h0 h1 hB hk O
    have h5 : ∑ y ∈ Y, boxMean K (comp K D O) (expOdds w t₁) J (f y) =
        (∑ I : Finset J, (∑ y ∈ Y, f y (ofBox I)) * weight (fun e : J ↦ K e)
          (fun e : J ↦ expOdds w t₁ e) (comp K D O) I) / ∑ I : Finset J, weight (fun e : J ↦ K e)
            (fun e : J ↦ expOdds w t₁ e) (comp K D O) I := by
      simp only [boxMean]
      rw [← mean_sum, mean]
    rw [h5, div_le_iff₀ hZ', ← hS, mul_div_assoc, ← hc] at h4
    simp only [hwall, hμ, weight_union hOJ, ← mul_sum, mul_left_comm _ (∏ e ∈ O, _)]
    refine mul_le_mul_of_nonneg_left ?_ h3.le
    rw [sum_congr rfl fun I _ ↦ by rw [sum_congr rfl fun y hy ↦ hloc y hy I]]
    exact h4
  have h2 : ∑ O, (∑ y ∈ Y, f y O) * μ O ≤ ∑ O, (S + k * (#(O \ J) * c)) * μ O := by
    rw [sum_eq_sum_box (J := J), sum_eq_sum_box (J := J)]
    exact sum_le_sum hgiven
  rw [← mean_sum, mean, div_le_iff₀ hZ]
  refine h2.trans (le_of_eq ?_)
  have h3 : mean μ (fun O ↦ (#(O \ J) : ℝ)) * ∑ O, μ O = ∑ O, (#(O \ J) : ℝ) * μ O :=
    div_mul_cancel₀ _ hZ.ne'
  rw [mul_div_assoc, ← hc, add_mul]
  simp only [add_mul, sum_add_distrib, ← mul_sum]
  congr 1
  calc _ = k * c * ∑ O, (#(O \ J) : ℝ) * μ O := by
        rw [mul_sum]
        exact sum_congr rfl fun O _ ↦ by ring
    _ = _ := by rw [← h3]; ring

/-- A bond is open with at most the probability of its odds. -/
theorem mean_mem_le {a : E → ℝ} (ha : ∀ e, 0 < a e) (e : E) :
    mean (weight K a D) (fun O ↦ if e ∈ O then 1 else 0) ≤ a e := by
  have hZ : 0 < ∑ O, weight K a D O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  rw [mean, div_le_iff₀ hZ]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  have h1 : ∀ O ∈ univ.filter (fun O : Finset E ↦ e ∈ O),
      weight K a D O ≤ a e * weight K a D (O.erase e) := fun O hO ↦ by
    have he := (mem_filter.1 hO).2
    rw [weight, weight, ← mul_prod_erase O a he, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun e _ ↦ (ha e).le)) (ha e).le
    exact Nat.cast_le.2 (Subgroup.card_le_of_le (comp_mono le_rfl (erase_subset e O)))
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (ha e).le
  rw [← sum_image (g := fun O : Finset E ↦ O.erase e) (f := weight K a D) fun O hO O' hO' h ↦ by
    have h2 := (mem_filter.1 hO).2
    have h3 := (mem_filter.1 hO').2
    have h4 : O.erase e = O'.erase e := h
    rw [← insert_erase h2, ← insert_erase h3, h4]]
  exact sum_le_univ_sum_of_nonneg fun O ↦ (weight_pos ha O).le

/-- **The mean number of the open bonds** in a set. -/
theorem mean_card_le {a : E → ℝ} (ha : ∀ e, 0 < a e) (F : Finset E) :
    mean (weight K a D) (fun O ↦ (#(O ∩ F) : ℝ)) ≤ ∑ e ∈ F, a e := by
  have h1 : (fun O : Finset E ↦ (#(O ∩ F) : ℝ)) = fun O ↦ ∑ e ∈ F, if e ∈ O then 1 else 0 :=
    funext fun O ↦ by rw [sum_boole, inter_comm, filter_mem_eq_inter]
  rw [h1, mean_sum]
  exact sum_le_sum fun e _ ↦ mean_mem_le ha e

end LGT.RandomCluster

namespace LGT.BadChains

open HomogeneousClusters

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] {G : Type*} [CommGroup G]
  [Finite G] {S : E → Finset V} {a : E → ℝ}

/-- **Free boxes without a common vertex are independent**: what is outside of `J₁` does not matter
for an event in `J₁`, if it has no vertex with `J₁` in common. -/
theorem freeBox_eq_of_separated (ha : ∀ e, 0 < a e) {J J₁ : Finset E} (hJ : J₁ ⊆ J)
    (hsep : ∀ e ∈ J₁, ∀ e' ∈ J, e' ∉ J₁ → Disjoint (S e) (S e')) {f : Finset E → ℝ}
    (hf : Monotone f) (hfJ : ∀ O, f O = f (O ∩ J₁)) :
    freeBox (fun e ↦ constOn G (S e)) (constOn G ∅) a J f =
      freeBox (fun e ↦ constOn G (S e)) (constOn G ∅) a J₁ f := by
  classical
  set K : E → Subgroup (V → G) := fun e ↦ constOn G (S e) with hK
  refine le_antisymm ?_ (freeBox_mono ha hJ hf hfJ)
  set V₂ : Set V := {v | ∃ e ∈ J, e ∉ J₁ ∧ v ∈ S e} with hV₂
  have h1 := mean_le_boxMean (K := boxSub K J) (D := constOn G ∅) (D' := trivOn G V₂) (J := J₁) ha
    (fun g _ u hu ↦ absurd hu (notMem_empty u)) (fun e he ↦ by
      rw [boxSub]
      split_ifs with h
      · intro g hg u hu v hv
        rw [hg u ⟨e, h, he, hu⟩, hg v ⟨e, h, he, hv⟩]
      · exact le_top) hf hfJ
  refine h1.trans (le_of_eq ?_)
  have h2 : (fun e : J₁ ↦ boxSub K J e) = fun e : J₁ ↦ K e :=
    funext fun e ↦ ite_eq_left (hJ e.property)
  rw [freeBox_eq ha hf hfJ, boxMean, boxMean, h2]
  refine (mean_eq_of_free_factor (N := trivOn G V₂ᶜ) ?_ ?_ (fun e g hg u hu v hv ↦ ?_) _).symm
  · refine le_antisymm (fun g _ u hu ↦ absurd hu (notMem_empty u)) fun g _ ↦ ?_
    refine Subgroup.mem_sup.2 ⟨fun v ↦ if v ∈ V₂ then 1 else g v, fun v hv ↦ ite_eq_left hv,
      fun v ↦ if v ∈ V₂ then g v else 1, fun v hv ↦ ite_eq_right hv, funext fun v ↦ ?_⟩
    rw [Pi.mul_apply]
    split_ifs <;> simp
  · refine Subgroup.disjoint_def.2 fun {g} h3 h4 ↦ funext fun v ↦ ?_
    by_cases hv : v ∈ V₂
    exacts [h3 v hv, h4 v hv]
  · have h3 : ∀ u ∈ S e, u ∈ V₂ᶜ := fun u hu ⟨e', he', h4, h5⟩ ↦
      disjoint_left.1 (hsep e e.property e' he' h4) hu h5
    rw [hg u (h3 u hu), hg v (h3 v hv)]

end LGT.BadChains

end

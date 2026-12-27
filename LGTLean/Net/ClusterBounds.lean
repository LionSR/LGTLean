/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HomogeneousClusters

/-!
# Bounds for random clusters by independent bonds, and automorphisms

* `LGT.RandomCluster.sum_open_le`, `LGT.RandomCluster.sum_closed_ge`: given an event `P` that does
  not depend on the elements of `F`, these are all open with at most the probability
  `Π_{e ∈ F} a_e/(1 + a_e)`, and all closed with at least the probability `Π_{e ∈ F} 1/(1 + a_e)`.
* `LGT.RandomCluster.sum_cut_ge`: all elements of `F₃` are closed, and at least one of `F₁` and one
  of `F₂`, with at least the probability
  `(1 - Π_{F₁} a_e/(1 + a_e)) (1 - Π_{F₂} a_e/(1 + a_e)) Π_{F₃} 1/(1 + a_e)`.
* `LGT.HomogeneousClusters.radiusProb_map`: an automorphism of the graph that preserves the distance
  and the odds preserves the probabilities of long connections.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {a : E → ℝ}

theorem weight_insert_le (ha : ∀ e, 0 < a e) {e : E} {O : Finset E} (he : e ∉ O) :
    weight K a D (insert e O) ≤ a e * weight K a D O := by
  rw [weight, weight, prod_insert he, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun e _ ↦ (ha e).le)) (ha e).le
  exact Nat.cast_le.2 (Nat.card_mono (Set.toFinite _) (comp_mono le_rfl (subset_insert e O)))

open scoped Classical in
/-- The weight of an event. -/
def eventWeight (K : E → Subgroup 𝒢) (a : E → ℝ) (D : Subgroup 𝒢) (P : Finset E → Prop) : ℝ :=
  ∑ O with P O, weight K a D O

/-- The event does not depend on the element `e`. -/
def IsFree (P : Finset E → Prop) (e : E) : Prop := ∀ O, P (insert e O) ↔ P O

theorem eventWeight_congr {P Q : Finset E → Prop} (h : ∀ O, P O ↔ Q O) :
    eventWeight K a D P = eventWeight K a D Q := by
  classical
  exact sum_congr (filter_congr fun O _ ↦ h O) fun _ _ ↦ rfl

theorem eventWeight_nonneg (ha : ∀ e, 0 < a e) (P : Finset E → Prop) :
    0 ≤ eventWeight K a D P := sum_nonneg fun O _ ↦ (weight_pos ha O).le

theorem eventWeight_mono (ha : ∀ e, 0 < a e) {P Q : Finset E → Prop} (h : ∀ O, P O → Q O) :
    eventWeight K a D P ≤ eventWeight K a D Q := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (fun O hO ↦
    mem_filter.2 ⟨mem_univ _, h O (mem_filter.1 hO).2⟩) fun O _ _ ↦ (weight_pos ha O).le

theorem eventWeight_split (P Q : Finset E → Prop) : eventWeight K a D P =
    eventWeight K a D (fun O ↦ P O ∧ Q O) + eventWeight K a D fun O ↦ P O ∧ ¬Q O := by
  classical
  simp only [eventWeight]
  rw [← sum_filter_add_sum_filter_not (univ.filter P) Q, filter_filter, filter_filter]

/-- **One element**: open sets are at most `a_e` times as likely as closed ones. -/
theorem eventWeight_mem_le (ha : ∀ e, 0 < a e) {P : Finset E → Prop} {e : E} (hP : IsFree P e) :
    eventWeight K a D (fun O ↦ P O ∧ e ∈ O) ≤
      a e * eventWeight K a D fun O ↦ P O ∧ ¬e ∈ O := by
  classical
  simp only [eventWeight]
  rw [mul_sum]
  refine (le_of_eq ?_).trans (sum_le_sum fun O hO ↦ weight_insert_le ha (mem_filter.1 hO).2.2)
  refine sum_nbij' (fun O ↦ O.erase e) (fun O ↦ insert e O) ?_ ?_ ?_ ?_ ?_
  · intro O hO
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hO
    refine mem_filter.2 ⟨mem_univ _, ?_, notMem_erase e O⟩
    rwa [← hP, insert_erase h2]
  · intro O hO
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hO
    exact mem_filter.2 ⟨mem_univ _, (hP O).2 h1, mem_insert_self e O⟩
  · intro O hO
    exact insert_erase (mem_filter.1 hO).2.2
  · intro O hO
    exact erase_insert (mem_filter.1 hO).2.2
  · intro O hO
    rw [insert_erase (mem_filter.1 hO).2.2]

/-- **The elements of `F` are all open** with at most the probability for independent elements. -/
theorem sum_open_le (ha : ∀ e, 0 < a e) {P : Finset E → Prop} (F : Finset E)
    (hP : ∀ e ∈ F, IsFree P e) : eventWeight K a D (fun O ↦ P O ∧ F ⊆ O) ≤
      (∏ e ∈ F, a e / (1 + a e)) * eventWeight K a D P := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert e F he ih =>
    have ih := ih fun e' h ↦ hP e' (mem_insert_of_mem h)
    have h0 := ha e
    have hfree : IsFree (fun O ↦ P O ∧ F ⊆ O) e := fun O ↦
      and_congr (hP e (mem_insert_self e F) O) (subset_insert_iff_of_notMem he)
    have h1 := eventWeight_mem_le (K := K) (D := D) ha hfree
    have h2 := eventWeight_split (K := K) (a := a) (D := D) (fun O ↦ P O ∧ F ⊆ O) fun O ↦ e ∈ O
    have h3 : eventWeight K a D (fun O ↦ P O ∧ insert e F ⊆ O) =
        eventWeight K a D fun O ↦ (P O ∧ F ⊆ O) ∧ e ∈ O := eventWeight_congr fun O ↦ by
      rw [insert_subset_iff]
      tauto
    rw [h3, prod_insert he, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), h2]
    linarith

/-- **The elements of `F` are all closed** with at least the probability for independent
elements. -/
theorem sum_closed_ge (ha : ∀ e, 0 < a e) {P : Finset E → Prop} (F : Finset E)
    (hP : ∀ e ∈ F, IsFree P e) : (∏ e ∈ F, (1 + a e)⁻¹) * eventWeight K a D P ≤
      eventWeight K a D fun O ↦ P O ∧ Disjoint F O := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert e F he ih =>
    have ih := ih fun e' h ↦ hP e' (mem_insert_of_mem h)
    have h0 := ha e
    have hfree : IsFree (fun O ↦ P O ∧ Disjoint F O) e := fun O ↦
      and_congr (hP e (mem_insert_self e F) O) (by
        rw [disjoint_insert_right]
        exact and_iff_right he)
    have h1 := eventWeight_mem_le (K := K) (D := D) ha hfree
    have h2 := eventWeight_split (K := K) (a := a) (D := D) (fun O ↦ P O ∧ Disjoint F O)
      fun O ↦ e ∈ O
    have h3 : eventWeight K a D (fun O ↦ P O ∧ Disjoint (insert e F) O) =
        eventWeight K a D fun O ↦ (P O ∧ Disjoint F O) ∧ ¬e ∈ O := eventWeight_congr fun O ↦ by
      rw [disjoint_insert_left]
      tauto
    rw [h3, prod_insert he, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith

/-- **A cut**: all elements of `F₃` are closed, and at least one of `F₁` and one of `F₂`. -/
theorem sum_cut_ge (ha : ∀ e, 0 < a e) {F₁ F₂ F₃ : Finset E} (h12 : Disjoint F₁ F₂)
    (h13 : Disjoint F₁ F₃) (h23 : Disjoint F₂ F₃) :
    (1 - ∏ e ∈ F₁, a e / (1 + a e)) * (1 - ∏ e ∈ F₂, a e / (1 + a e)) * (∏ e ∈ F₃, (1 + a e)⁻¹) *
      eventWeight K a D (fun _ ↦ True) ≤
        eventWeight K a D fun O ↦ ¬F₁ ⊆ O ∧ ¬F₂ ⊆ O ∧ Disjoint F₃ O := by
  have hle : ∀ F : Finset E, ∏ e ∈ F, a e / (1 + a e) ≤ 1 := fun F ↦
    prod_le_one₀ (fun e _ ↦ div_nonneg (ha e).le (by linarith [ha e])) fun e _ ↦
      (div_le_one (by linarith [ha e])).2 (by linarith)
  have hsub : ∀ {F F' : Finset E}, Disjoint F F' → ∀ e ∈ F', IsFree (fun O ↦ F ⊆ O) e :=
    fun h e he O ↦ subset_insert_iff_of_notMem fun h' ↦ disjoint_left.1 h h' he
  have hdis : ∀ {F F' : Finset E}, Disjoint F F' → ∀ e ∈ F', IsFree (fun O ↦ Disjoint F O) e :=
    fun h e he O ↦ by
      beta_reduce
      rw [disjoint_insert_right]
      exact and_iff_right fun h' ↦ disjoint_left.1 h h' he
  -- the closed elements
  have h1 := sum_closed_ge (K := K) (D := D) (P := fun _ ↦ True) ha F₃ fun _ _ _ ↦ Iff.rfl
  -- one of `F₁`
  have h2 := sum_open_le (K := K) (D := D) (P := fun O ↦ True ∧ Disjoint F₃ O) ha F₁
    fun e he O ↦ and_congr Iff.rfl (hdis h13.symm e he O)
  have h3 := eventWeight_split (K := K) (a := a) (D := D) (fun O ↦ True ∧ Disjoint F₃ O)
    fun O ↦ F₁ ⊆ O
  -- one of `F₂`
  have h4 := sum_open_le (K := K) (D := D) (P := fun O ↦ (True ∧ Disjoint F₃ O) ∧ ¬F₁ ⊆ O) ha F₂
    fun e he O ↦ and_congr (and_congr Iff.rfl (hdis h23.symm e he O))
      (not_congr (hsub h12 e he O))
  have h5 := eventWeight_split (K := K) (a := a) (D := D)
    (fun O ↦ (True ∧ Disjoint F₃ O) ∧ ¬F₁ ⊆ O) fun O ↦ F₂ ⊆ O
  have h6 : eventWeight K a D (fun O ↦ ¬F₁ ⊆ O ∧ ¬F₂ ⊆ O ∧ Disjoint F₃ O) =
      eventWeight K a D fun O ↦ ((True ∧ Disjoint F₃ O) ∧ ¬F₁ ⊆ O) ∧ ¬F₂ ⊆ O :=
    eventWeight_congr fun O ↦ by tauto
  rw [h6]
  have h7 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hle F₁))
  have h8 := mul_le_mul_of_nonneg_left (show (1 - ∏ e ∈ F₁, a e / (1 + a e)) *
    eventWeight K a D (fun O ↦ True ∧ Disjoint F₃ O) ≤
      eventWeight K a D fun O ↦ (True ∧ Disjoint F₃ O) ∧ ¬F₁ ⊆ O by linarith)
        (sub_nonneg.2 (hle F₂))
  have h9 := mul_le_mul_of_nonneg_left h7 (sub_nonneg.2 (hle F₂))
  linarith

open scoped Classical in
/-- The mean of the indicator of an event. -/
theorem mean_event (P : Finset E → Prop) : mean (weight K a D) (fun O ↦ if P O then 1 else 0) =
    eventWeight K a D P / eventWeight K a D fun _ ↦ True := by
  simp [mean, eventWeight, sum_filter]

theorem eventWeight_true_pos (ha : ∀ e, 0 < a e) : 0 < eventWeight K a D fun _ ↦ True := by
  classical
  simp only [eventWeight, filter_true]
  exact sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty

end LGT.RandomCluster

namespace LGT.HomogeneousClusters

open LGT.RandomCluster

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Type*} [CommGroup G] [Finite G] {S : E → Finset V} {ρ : V → V → ℝ} {a : E → ℝ}

section Map

variable (φ : V ≃ V) (ψ : E ≃ E) (hS : ∀ e, S (ψ e) = (S e).map φ.toEmbedding)
include hS

theorem reach_map {O : Finset E} {b : Finset V} {v : V} :
    Reach S (O.map ψ.toEmbedding) (b.map φ.toEmbedding) (φ v) ↔ Reach S O b v := by
  constructor
  · intro h
    have key : ∀ w, Reach S (O.map ψ.toEmbedding) (b.map φ.toEmbedding) w →
        Reach S O b (φ.symm w) := fun w hw ↦ by
      induction hw with
      | start hw =>
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
        exact .start (by simpa using hu)
      | @step u w e _ he hu hw ih =>
        obtain ⟨e', he', rfl⟩ := mem_map.1 he
        have h1 : ∀ x, x ∈ S (ψ e') → φ.symm x ∈ S e' := fun x hx ↦ by
          rw [hS] at hx
          obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
          simpa using hy
        exact .step ih he' (h1 _ hu) (h1 _ hw)
    simpa using key _ h
  · intro h
    induction h with
    | start hv => exact .start (mem_map_of_mem _ hv)
    | @step u w e _ he hu hw ih =>
      have h1 : ∀ x ∈ S e, φ x ∈ S (ψ e) := fun x hx ↦ by
        rw [hS]
        exact mem_map_of_mem _ hx
      exact .step ih (mem_map_of_mem _ he) (h1 _ hu) (h1 _ hw)

theorem clusterWeight_map (ha : ∀ e, a (ψ e) = a e) (B : Finset V) (O : Finset E) :
    clusterWeight G S a (B.map φ.toEmbedding) (O.map ψ.toEmbedding) = clusterWeight G S a B O := by
  rw [clusterWeight, clusterWeight, weight, weight, prod_map]
  congr 1
  · exact prod_congr rfl fun e _ ↦ ha e
  · congr 1
    have hc : ∀ (C : Finset V) (g : V → G), g ∈ constOn G (C.map φ.toEmbedding) ↔
        g ∘ φ ∈ constOn G C := fun C g ↦ by
      constructor
      · exact fun h u hu v hv ↦ h _ (mem_map_of_mem _ hu) _ (mem_map_of_mem _ hv)
      · intro h u hu v hv
        obtain ⟨u', hu', rfl⟩ := mem_map.1 hu
        obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
        exact h u' hu' v' hv'
    refine Nat.card_congr ((φ.arrowCongr (Equiv.refl G)).symm.subtypeEquiv fun g ↦ ?_)
    rw [mem_comp, mem_comp]
    refine and_congr (hc B g) ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
    · have h1 := h _ (mem_map_of_mem _ he)
      change g ∈ constOn G (S (ψ e)) at h1
      rw [hS] at h1
      exact (hc _ g).1 h1
    · obtain ⟨e', he', rfl⟩ := mem_map.1 he
      change g ∈ constOn G (S (ψ e'))
      rw [hS]
      exact (hc _ g).2 (h e' he')

/-- **Automorphisms** of the graph that preserve the distance and the odds. -/
theorem radiusProb_map (ha : ∀ e, a (ψ e) = a e) (hρ : ∀ x y, ρ (φ x) (φ y) = ρ x y) (n : ℕ)
    (x : V) : radiusProb G S ρ a n (φ x) = radiusProb G S ρ a n x := by
  classical
  have h1 : ∀ k, far ρ (φ x) k = (far ρ x k).map φ.toEmbedding := fun k ↦ by
    ext y
    rw [mem_far, mem_map_equiv, mem_far, ← hρ x, Equiv.apply_symm_apply]
  have h2 : ∀ F : Finset E → ℝ, ∑ O, F O = ∑ O : Finset E, F (O.map ψ.toEmbedding) := fun F ↦
    (Equiv.sum_comp (Equiv.finsetCongr ψ) F).symm
  rw [radiusProb, radiusProb, mean, mean, h2, h2 (clusterWeight G S a _)]
  simp only [h1, clusterWeight_map φ ψ hS ha, reach_map φ ψ hS]

end Map

end LGT.HomogeneousClusters

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FactorClusters
import LGTLean.Net.SpaceTimeBox
import LGTLean.Net.WiredShell

/-!
# Open bonds outside of a part of a graph

The random clusters of a finite graph for a finite group `G`, as clusters with a factor
(`LGTLean/Net/FactorClusters.lean`): the factor of a set of open bonds is the number of the
functions on the vertices, in a given subgroup, that are equal at the ends of the open bonds. The
probabilities of the bonds may be zero or one.

* `LGT.RandomCluster.compFactor`: the factor, for any family of subgroups.
* `LGT.RandomCluster.mean_outerValues_eq_weight`: if the elements outside a set `I` are given,
  the mean is that of the random clusters `LGT.RandomCluster.weight` on `I`.
* `LGT.HomogeneousClusters.mean_reach_le_add`: **let `η` be open bonds outside of `I`, with all
  their ends in `T`. The probability that `x` and `y` are joined is at most the one without `η`,
  plus the probability that `x` is joined to `T` in `I`, if `T` is wired.**

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT

namespace RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [DecidableEq E]

/-- **The number of the elements that satisfy the constraints**, as a factor. -/
def compFactor (K : E → Subgroup 𝒢) (D : Subgroup 𝒢) : ClusterFactor E where
  toFun O := Nat.card (comp K D O)
  pos _ := Nat.cast_pos.2 Nat.card_pos
  anti h := by exact_mod_cast Nat.card_mono (Set.toFinite _) (comp_mono (K := K) (le_refl D) h)
  mul_le O O' := by
    have h := weight_mul_weight_le (K := K) (a := fun _ ↦ 1) (fun _ ↦ zero_le_one) (le_refl D) O O'
    simpa only [weight, prod_const_one, one_mul] using h

variable [Fintype E] {K : E → Subgroup 𝒢} {D : Subgroup 𝒢}

/-- **Given elements outside of `I`.** -/
theorem mean_outerValues_eq_weight {I η : Finset E} (hη : Disjoint η I) {p : E → ℝ}
    (hp1 : ∀ e ∈ I, p e < 1) (F : Finset E → ℝ) :
    FactorClusters.mean (compFactor K D) (SpinClusters.outerValues I p η) F =
      DecisionTree.mean (weight (fun e : I ↦ K e) (fun e ↦ p e / (1 - p e)) (comp K D η))
        fun O ↦ F (O.map (Function.Embedding.subtype _) ∪ η) := by
  classical
  set c : ℝ := ∏ e ∈ I, (1 - p e) with hc
  have hc0 : c ≠ 0 := prod_ne_zero_iff.2 fun e he ↦ (sub_pos.2 (hp1 e he)).ne'
  have hs : η \ I = η := sdiff_eq_self_of_disjoint hη
  have hsub : ∀ O : Finset I, O.map (Function.Embedding.subtype _) ⊆ I := fun O e he ↦ by
    obtain ⟨x, -, rfl⟩ := mem_map.1 he
    exact x.property
  -- one set
  have h1 : ∀ O : Finset I, (∏ e ∈ I, if e ∈ O.map (Function.Embedding.subtype _) then p e else
      1 - p e) * compFactor K D (O.map (Function.Embedding.subtype _) ∪ η) =
        c * weight (fun e : I ↦ K e) (fun e ↦ p e / (1 - p e)) (comp K D η) O := fun O ↦ by
    have h2 : Nat.card (comp K D (O.map (Function.Embedding.subtype _) ∪ η)) =
        Nat.card (comp (fun e : I ↦ K e) (comp K D η) O) := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ ?_)
      simp only [mem_comp, mem_union, mem_map, Function.Embedding.subtype_apply]
      constructor
      · exact fun h ↦ ⟨⟨h.1, fun e he ↦ h.2 e (.inr he)⟩, fun e he ↦ h.2 e (.inl ⟨e, he, rfl⟩)⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩
        refine ⟨h3, ?_⟩
        rintro e (⟨x, hx, rfl⟩ | he)
        exacts [h5 x hx, h4 e he]
    have h3 : (∏ e ∈ I, if e ∈ O.map (Function.Embedding.subtype _) then p e else 1 - p e) =
        c * ∏ e ∈ O, p e / (1 - p e) := by
      have h4 : ∏ e ∈ O, p e / (1 - p e) =
          ∏ e ∈ I, if e ∈ O.map (Function.Embedding.subtype _) then p e / (1 - p e) else 1 := by
        rw [prod_ite_mem, inter_eq_right.2 (hsub O), prod_map]
        rfl
      rw [h4, hc, ← prod_mul_distrib]
      refine prod_congr rfl fun e he ↦ ?_
      split_ifs
      · rw [mul_div_cancel₀ _ (sub_pos.2 (hp1 e he)).ne']
      · rw [mul_one]
    change _ * ((Nat.card (comp K D (O.map (Function.Embedding.subtype _) ∪ η)) : ℕ) : ℝ) = _
    rw [h2, h3, weight, mul_assoc]
  have h2 : ∀ G : Finset E → ℝ, ∑ O, G O * FactorClusters.weight (compFactor K D)
      (SpinClusters.outerValues I p η) O = c * ∑ O : Finset I,
        G (O.map (Function.Embedding.subtype _) ∪ η) *
          weight (fun e : I ↦ K e) (fun e ↦ p e / (1 - p e)) (comp K D η) O := fun G ↦ by
    rw [FactorClusters.sum_outerValues, hs, mul_sum]
    symm
    refine sum_bij (fun O _ ↦ O.map (Function.Embedding.subtype _))
      (fun O _ ↦ mem_powerset.2 (hsub O)) (fun O _ O' _ h ↦ map_injective _ h) (fun A hA ↦ ?_)
      fun O _ ↦ ?_
    · refine ⟨A.subtype (· ∈ I), mem_univ _, ?_⟩
      ext e
      simp only [mem_map, mem_subtype, Function.Embedding.subtype_apply]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun he ↦ ⟨⟨e, mem_powerset.1 hA he⟩, he, rfl⟩⟩
    · rw [h1 O]
      ring
  have h3 := h2 fun _ ↦ 1
  simp only [one_mul] at h3
  rw [FactorClusters.mean, DecisionTree.mean, h2, h3, mul_div_mul_left _ _ hc0]

end RandomCluster

namespace HomogeneousClusters

open Clusters RandomCluster DecisionTree

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Type*} [CommGroup G] [Finite G] {S : E → Finset V}

variable (G S) in
/-- The factor of the clusters of a graph, with a wired set `B`. -/
def clusterFactor (B : Finset V) : ClusterFactor E :=
  compFactor (fun e ↦ constOn G (S e)) (constOn G B)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Connections by bonds in a set `I`. -/
theorem reach_map_subtype {I : Finset E} {O : Finset I} {b : Finset V} {v : V} :
    Reach S (O.map (Function.Embedding.subtype _)) b v ↔ Reach (fun e : I ↦ S e) O b v := by
  constructor
  · intro h
    induction h with
    | start h => exact .start h
    | step _ he hu hv ih =>
      obtain ⟨e, he', rfl⟩ := mem_map.1 he
      exact ih.step he' hu hv
  · intro h
    induction h with
    | start h => exact .start h
    | step _ he hu hv ih => exact ih.step (mem_map_of_mem _ he) hu hv

open scoped Classical in
/-- **Open bonds outside.** See the module docstring. -/
theorem mean_reach_le_add {I η : Finset E} (hη : Disjoint η I) {p : E → ℝ}
    (hp : ∀ e ∈ I, 0 < p e) (hp1 : ∀ e ∈ I, p e < 1) {T : Finset V} (hT : ∀ e ∈ η, S e ⊆ T)
    (x y : V) :
    FactorClusters.mean (clusterFactor G S ∅) (SpinClusters.outerValues I p η)
        (fun O ↦ if Reach S O {x} y then 1 else 0) ≤
      FactorClusters.mean (clusterFactor G S ∅) (SpinClusters.outerValues I p ∅)
          (fun O ↦ if Reach S O {x} y then 1 else 0) +
        FactorClusters.mean (clusterFactor G S T) (SpinClusters.outerValues I p ∅)
          fun O ↦ if Reach S O T x then 1 else 0 := by
  let S₀ : I → Finset V := fun e ↦ S e
  let a : I → ℝ := fun e ↦ p e / (1 - p e)
  have ha : ∀ e, 0 < a e := fun e ↦ div_pos (hp e e.property) (sub_pos.2 (hp1 e e.property))
  -- connections in `I`
  have hr : ∀ (O : Finset I) (b : Finset V) (v : V),
      Reach S (O.map (Function.Embedding.subtype _)) b v ↔ Reach S₀ O b v := fun O b v ↦
    reach_map_subtype
  have hr' : ∀ (O : Finset I) (v : V), Reach S (O.map (Function.Embedding.subtype _) ∪ η) {x} v →
      Reach S₀ O {x} v ∨ Reach S₀ O T x := fun O v h ↦ by
    induction h with
    | start h => exact .inl (.start h)
    | step _ he hu hv ih =>
      refine ih.elim (fun ih ↦ ?_) .inr
      rcases mem_union.1 he with he | he
      · obtain ⟨e, he', rfl⟩ := mem_map.1 he
        exact .inl (ih.step he' hu hv)
      · exact .inr (SpaceTime.reach_symm ih (.start (hT _ he hu)))
  have hD : ∀ B : Finset V, comp (fun e ↦ constOn G (S e)) (constOn G B) (∅ : Finset E) =
      constOn G B := fun B ↦ by ext g; simp [mem_comp]
  simp only [clusterFactor]
  rw [mean_outerValues_eq_weight hη hp1, mean_outerValues_eq_weight (disjoint_empty_left I) hp1,
    mean_outerValues_eq_weight (disjoint_empty_left I) hp1, hD, hD]
  simp only [union_empty, hr]
  -- the vertices in `T` are wired
  let J : Finset I → ℝ := fun O ↦ if Reach S₀ O {x} y then 1 else 0
  let f : Finset I → ℝ := fun O ↦ if Reach S₀ O T x then 1 else J O
  have hJ0 : ∀ O, 0 ≤ J O := reach_nonneg _ _
  have hJ1 : ∀ O, J O ≤ 1 := fun O ↦ by simp only [J]; split_ifs <;> norm_num
  have hf : Monotone f := fun O O' h ↦ by
    simp only [f]
    by_cases h1 : Reach S₀ O T x
    · rw [ite_eq_left h1, ite_eq_left (h1.mono h)]
    · rw [ite_eq_right h1]
      split_ifs
      · exact hJ1 O
      · exact monotone_reach {x} y h
  have hle : constOn G T ≤ comp (fun e ↦ constOn G (S e)) (constOn G ∅) η := fun g hg ↦
    mem_comp.2 ⟨fun u hu ↦ (notMem_empty u hu).elim,
      fun e he u hu v hv ↦ hg u (hT e he hu) v (hT e he hv)⟩
  have h1 : DecisionTree.mean (weight (fun e : I ↦ constOn G (S e)) a
      (comp (fun e ↦ constOn G (S e)) (constOn G ∅) η)) (fun O ↦
        if Reach S (O.map (Function.Embedding.subtype _) ∪ η) {x} y then 1 else 0) ≤
      DecisionTree.mean (clusterWeight G S₀ a T) f := by
    refine le_trans (mean_mono (weight_pos ha) fun O ↦ ?_) (RandomCluster.mean_le_mean ha hle hf)
    simp only [f, J]
    by_cases h2 : Reach S (O.map (Function.Embedding.subtype _) ∪ η) {x} y
    · rw [ite_eq_left h2]
      rcases hr' O y h2 with h3 | h3
      · split_ifs <;> norm_num
      · rw [ite_eq_left h3]
    · rw [ite_eq_right h2]
      split_ifs <;> norm_num
  refine h1.trans ?_
  have h2 := mean_unreached_le (G := G) (S := S₀) (B := T) ha hJ0 (monotone_reach {x} y) {x}
    fun O h ↦ by
      have h4 : ∀ v, Reach S₀ O {x} v → Reach S₀ (O \ touching S₀ T O) {x} v := fun v hv ↦ by
        have h5 : ∀ v, Reach S₀ O {x} v → ¬Reach S₀ O T v := fun v hv h6 ↦ by
          exact h x (mem_singleton_self x) (SpaceTime.reach_symm hv h6)
        induction hv with
        | start hv => exact .start hv
        | @step u w e hr he hu hw ih =>
          refine .step ih (mem_sdiff.2 ⟨he, fun h6 ↦ ?_⟩) hu hw
          obtain ⟨v', hv', h7⟩ := mem_touching.1 h6
          exact h5 u hr (h7.step he hv' hu)
      simp only [J]
      split_ifs with h5 h6
      exacts [le_rfl, (h6 (h4 _ h5)).elim, zero_le_one, le_rfl]
  simp only [mem_singleton, exists_eq_left] at h2
  have hpos := clusterWeight_pos (G := G) (S := S₀) ha T
  have h3 : DecisionTree.mean (clusterWeight G S₀ a T) f =
      DecisionTree.mean (clusterWeight G S₀ a T) (fun O ↦ if Reach S₀ O T x then 0 else J O) +
        DecisionTree.mean (clusterWeight G S₀ a T) fun O ↦ if Reach S₀ O T x then 1 else 0 := by
    rw [DecisionTree.mean, DecisionTree.mean, DecisionTree.mean, ← add_div, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun O _ ↦ ?_
    simp only [f]
    split_ifs <;> ring
  rw [h3]
  exact add_le_add_left h2 _

end HomogeneousClusters

end LGT

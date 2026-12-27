/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterWeights
import LGTLean.Net.ElementInfluence
import LGTLean.Net.OuterWiring
import LGTLean.Net.WiredComparison

/-!
# The weight of the random clusters with any number of colours

A graph with the bonds `e`, their ends `S e`, and a finite group `G` with `q` elements, the
colours. The weight of a set `O` of open bonds is `Π_{e ∈ O} a_e` times the number of the functions
on the vertices with values in `G` that are constant on the clusters of `O`, divided by the number
of all functions (`LGT.HomogeneousClusters.colourWeight`).

* `LGT.HomogeneousClusters.isMultiplicative_colourWeight`: it is a product for sets of bonds without
  a common vertex, so the bounds for chains of clusters of `LGTLean/Net/BadShell.lean` hold.
* `LGT.FactorClusters.prod_mul_mean_le`: **positive association with given open elements.** For an
  increasing function `F ≥ 0` and a set `F'` of elements, `Π_{e ∈ F'} s_e` times the mean of `F` is
  at most the mean of `F` on the event that all elements of `F'` are open; `s_e` is a lower bound
  for the probability that `e` is open, given the others.
* `LGT.HomogeneousClusters.sum_joined_sets_le`: **two sets of vertices, each joined by a given set
  of bonds**: the probability that they are joined to each other is at most that for one vertex of
  each, up to the factor for these bonds.

For two colours this is `LGTLean/Net/ClusterWeights.lean`. This file mentions no gauge theory; it
belongs in QICLean.
-/

open Finset

set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT

namespace FactorClusters

open SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E] {f : ClusterFactor E} {p : E → ℝ}

open scoped Classical in
/-- One element. -/
theorem mul_mean_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {e : E} {κ s : ℝ} (hκ : 0 < κ)
    (hκf : ∀ O, κ ≤ ratio f e O) (hs : s * (p e * κ + (1 - p e)) ≤ p e * κ) (hs1 : s ≤ 1)
    {F : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F) :
    s * mean f p F ≤ mean f p fun O ↦ if e ∈ O then F O else 0 := by
  rw [mean, mean, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sum_nonneg fun O _ ↦ weight_nonneg hp hp1 O)
  rw [sum_weight_split e, sum_weight_split e fun O ↦ if e ∈ O then F O else 0, mul_sum]
  refine sum_le_sum fun O _ ↦ ?_
  have hw : 0 ≤ weight f (Function.update p e 0) O := weight_nonneg (fun i ↦ by
    by_cases h : i = e
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hp i) (fun i ↦ by
    by_cases h : i = e
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hp1 i) O
  by_cases he : e ∈ O
  · have h0 : weight f (Function.update p e 0) O = 0 := by
      rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul]
      rw [ite_eq_left he, Function.update_self]
    rw [h0, mul_zero, mul_zero, mul_zero]
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hw
    rw [ite_eq_right he, ite_eq_left (mem_insert_self e O), mul_zero, zero_add]
    have h1 : F O ≤ F (insert e O) := hF (subset_insert e O)
    have h2 := hκf O
    have h3 := hF0 (insert e O)
    have hq := sub_nonneg.2 (hp1 e)
    set r := ratio f e O with hr
    set x := F (insert e O) with hx
    rcases le_total s 0 with hs0 | hs0
    · refine le_trans (mul_nonpos_of_nonpos_of_nonneg hs0 ?_) ?_
      · exact add_nonneg (mul_nonneg hq (hF0 O))
          (mul_nonneg (hp e) (mul_nonneg h3 (hκ.le.trans h2)))
      · exact mul_nonneg (hp e) (mul_nonneg h3 (hκ.le.trans h2))
    · -- the worst case is `r = κ` and `F O = x`
      have h4 : s * (1 - p e) ≤ (1 - s) * (p e * r) := by
        have h5 : (1 - s) * (p e * κ) ≤ (1 - s) * (p e * r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hp e)) (sub_nonneg.2 hs1)
        nlinarith
      have h5 : s * ((1 - p e) * F O) ≤ s * ((1 - p e) * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hq) hs0
      have h6 := mul_le_mul_of_nonneg_right h4 h3
      nlinarith

open scoped Classical in
/-- **Positive association with given open elements.** See the module docstring. -/
theorem prod_mul_mean_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {κ : ℝ} (hκ : 0 < κ)
    (F' : Finset E) (hκf : ∀ e ∈ F', ∀ O, κ ≤ ratio f e O) {s : E → ℝ} (hs0 : ∀ e ∈ F', 0 ≤ s e)
    (hs : ∀ e ∈ F', s e * (p e * κ + (1 - p e)) ≤ p e * κ) (hs1 : ∀ e ∈ F', s e ≤ 1)
    {F : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF : Monotone F) :
    (∏ e ∈ F', s e) * mean f p F ≤ mean f p fun O ↦ if F' ⊆ O then F O else 0 := by
  induction F' using Finset.induction_on generalizing F with
  | empty => simp
  | insert e F' he ih =>
    have h1 := mul_mean_le hp hp1 hκ (hκf e (mem_insert_self e F')) (hs e (mem_insert_self e F'))
      (hs1 e (mem_insert_self e F')) hF0 hF
    have h2 := ih (fun i hi ↦ hκf i (mem_insert_of_mem hi))
      (fun i hi ↦ hs0 i (mem_insert_of_mem hi)) (fun i hi ↦ hs i (mem_insert_of_mem hi))
      (fun i hi ↦ hs1 i (mem_insert_of_mem hi))
      (F := fun O ↦ if e ∈ O then F O else 0) (fun O ↦ by split_ifs; exacts [hF0 O, le_rfl])
      fun O O' h ↦ by
        beta_reduce
        by_cases h3 : e ∈ O
        · rw [ite_eq_left h3, ite_eq_left (h h3)]; exact hF h
        · rw [ite_eq_right h3]; split_ifs; exacts [hF0 O', le_rfl]
    have h3 : 0 ≤ ∏ i ∈ F', s i := prod_nonneg fun i hi ↦ hs0 i (mem_insert_of_mem hi)
    rw [prod_insert he, mul_comm (s e), mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 h3).trans (h2.trans (le_of_eq ?_))
    congr 1
    funext O
    by_cases h4 : e ∈ O <;> by_cases h5 : F' ⊆ O <;> simp [insert_subset_iff, h4, h5]

end FactorClusters

namespace HomogeneousClusters

open Clusters RandomCluster

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Type*} [CommGroup G] [Finite G] {S : E → Finset V} {a : E → ℝ}

variable (G S) in
/-- The number of the functions that are constant on the clusters. -/
def colourCount (O : Finset E) : ℕ :=
  Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G ∅) O)

variable (G S) in
/-- **The weight with the colours `G`.** -/
def colourWeight (a : E → ℝ) (O : Finset E) : ℝ :=
  oddsWeight a O * (colourCount G S O / colourCount G S ∅)

omit [Fintype E] [DecidableEq E] in
theorem colourCount_pos (O : Finset E) : 0 < colourCount G S O := Nat.card_pos

omit [Fintype V] [Fintype E] [DecidableEq E] [Finite G] in
theorem mem_comp_empty {g : V → G} {O : Finset E} :
    g ∈ comp (fun e ↦ constOn G (S e)) (constOn G ∅) O ↔
      ∀ e ∈ O, ∀ u ∈ S e, ∀ v ∈ S e, g u = g v := by
  rw [mem_comp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun u hu ↦ (notMem_empty u hu).elim, h⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq E] [Finite G] in
theorem colourWeight_nonneg (ha : ∀ e, 0 ≤ a e) (O : Finset E) : 0 ≤ colourWeight G S a O :=
  mul_nonneg (prod_nonneg fun e _ ↦ ha e) (by positivity)

open scoped Classical in
omit [Fintype V] [Fintype E] [Finite G] in
/-- The numbers for two sets of bonds without a common vertex. -/
theorem colourCount_union {O₁ O₂ : Finset E}
    (h : ∀ e₁ ∈ O₁, ∀ e₂ ∈ O₂, Disjoint (S e₁) (S e₂)) :
    colourCount G S (O₁ ∪ O₂) * colourCount G S ∅ = colourCount G S O₁ * colourCount G S O₂ := by
  -- exchange the values at the vertices of the first set
  let W : Set V := {v | ∃ e ∈ O₁, v ∈ S e}
  let mix : (V → G) → (V → G) → V → G := fun g g' v ↦ if v ∈ W then g v else g' v
  have hm1 : ∀ {g g' : V → G}, g ∈ comp (fun e ↦ constOn G (S e)) (constOn G ∅) O₁ →
      mix g g' ∈ comp (fun e ↦ constOn G (S e)) (constOn G ∅) O₁ := fun {g g'} hg ↦ by
    rw [mem_comp_empty] at hg ⊢
    intro e he u hu v hv
    simp only [mix, ite_eq_left (show u ∈ W from ⟨e, he, hu⟩),
      ite_eq_left (show v ∈ W from ⟨e, he, hv⟩)]
    exact hg e he u hu v hv
  have hm2 : ∀ {g g' : V → G}, g' ∈ comp (fun e ↦ constOn G (S e)) (constOn G ∅) O₂ →
      mix g g' ∈ comp (fun e ↦ constOn G (S e)) (constOn G ∅) O₂ := fun {g g'} hg ↦ by
    rw [mem_comp_empty] at hg ⊢
    intro e he u hu v hv
    have h1 : ∀ x ∈ S e, x ∉ W := fun x hx ⟨e₁, he₁, hx'⟩ ↦
      disjoint_left.1 (h e₁ he₁ e he) hx' hx
    simp only [mix, ite_eq_right (h1 u hu), ite_eq_right (h1 v hv)]
    exact hg e he u hu v hv
  have hmix : ∀ g g' : V → G, mix (mix g g') (mix g' g) = g := fun g g' ↦ funext fun v ↦ by
    by_cases hv : v ∈ W <;> simp [mix, hv]
  have hall : ∀ g : V → G, g ∈ comp (fun e ↦ constOn G (S e)) (constOn G ∅) (∅ : Finset E) :=
    fun g ↦ mem_comp_empty.2 fun e he ↦ (notMem_empty e he).elim
  have hsub : ∀ {g : V → G}, g ∈ comp (fun e ↦ constOn G (S e)) (constOn G ∅) (O₁ ∪ O₂) ↔
      g ∈ comp (fun e ↦ constOn G (S e)) (constOn G ∅) O₁ ∧
        g ∈ comp (fun e ↦ constOn G (S e)) (constOn G ∅) O₂ := fun {g} ↦ by
    simp only [mem_comp_empty, mem_union]
    exact ⟨fun h ↦ ⟨fun e he ↦ h e (.inl he), fun e he ↦ h e (.inr he)⟩,
      fun h e he ↦ he.elim (h.1 e) (h.2 e)⟩
  simp only [colourCount]
  rw [← Nat.card_prod, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x ↦ (⟨mix x.1.val x.2.val, hm1 (hsub.1 x.1.property).1⟩,
        ⟨mix x.2.val x.1.val, hm2 (hsub.1 x.1.property).2⟩)
      invFun := fun x ↦ (⟨mix x.1.val x.2.val, hsub.2 ⟨hm1 x.1.property, hm2 x.2.property⟩⟩,
        ⟨mix x.2.val x.1.val, hall _⟩)
      left_inv := fun x ↦ Prod.ext (Subtype.ext (hmix _ _)) (Subtype.ext (hmix _ _))
      right_inv := fun x ↦ Prod.ext (Subtype.ext (hmix _ _)) (Subtype.ext (hmix _ _)) }

omit [Fintype E] in
/-- **The weight is a product** for sets of bonds without a common vertex. -/
theorem isMultiplicative_colourWeight (hS : ∀ e, (S e).Nonempty) (a : E → ℝ) :
    IsMultiplicative S (colourWeight G S a) := fun O₁ O₂ h ↦ by
  have h1 := congrArg (Nat.cast : ℕ → ℝ) (colourCount_union (G := G) h)
  push_cast at h1
  have h0 : (colourCount G S ∅ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (colourCount_pos ∅).ne'
  rw [colourWeight, colourWeight, colourWeight, isMultiplicative_oddsWeight hS a O₁ O₂ h]
  field_simp
  linear_combination oddsWeight a O₁ * oddsWeight a O₂ * h1

/-! ### Allowed bonds -/

/-- The probability of a bond with the odds `a`. -/
def oddsProb (a : E → ℝ) (e : E) : ℝ := a e / (1 + a e)

omit [Fintype E] in
theorem allowed_nonneg (ha : ∀ e, 0 ≤ a e) (D : Finset E) (e : E) :
    0 ≤ SpinClusters.outerValues D (oddsProb a) ∅ e :=
  SpinClusters.outerValues_nonneg D (fun e ↦ div_nonneg (ha e) (by linarith [ha e])) ∅ e

omit [Fintype E] in
theorem allowed_le_one (ha : ∀ e, 0 ≤ a e) (D : Finset E) (e : E) :
    SpinClusters.outerValues D (oddsProb a) ∅ e ≤ 1 :=
  SpinClusters.outerValues_le_one D (fun e ↦ (div_le_one (by linarith [ha e])).2
    (by linarith [ha e])) ∅ e

omit [Fintype E] in
theorem allowed_mono (ha : ∀ e, 0 ≤ a e) {D D' : Finset E} (h : D ⊆ D') (e : E) :
    SpinClusters.outerValues D (oddsProb a) ∅ e ≤ SpinClusters.outerValues D' (oddsProb a) ∅ e := by
  by_cases he : e ∈ D
  · simp [SpinClusters.outerValues, he, h he]
  · rw [show SpinClusters.outerValues D (oddsProb a) ∅ e = 0 by simp [SpinClusters.outerValues, he]]
    exact allowed_nonneg ha D' e

/-- **Sums over the subsets of a set `D` of allowed bonds** as means. -/
theorem mean_mul_sum_colourWeight (ha : ∀ e, 0 ≤ a e) (D : Finset E) (F : Finset E → ℝ) :
    FactorClusters.mean (clusterFactor G S ∅) (SpinClusters.outerValues D (oddsProb a) ∅) F *
      ∑ O ∈ D.powerset, colourWeight G S a O = ∑ O ∈ D.powerset, F O * colourWeight G S a O := by
  set c : ℝ := (∏ e ∈ D, (1 - oddsProb a e)) * colourCount G S ∅ with hc
  have h1 : ∀ e, 1 - oddsProb a e = 1 / (1 + a e) := fun e ↦ by
    have := ha e
    rw [oddsProb]
    field_simp
    ring
  have h0 : (colourCount G S ∅ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (colourCount_pos ∅).ne'
  have hc0 : c ≠ 0 := mul_ne_zero (prod_ne_zero_iff.2 fun e _ ↦ by
    rw [h1]
    have := ha e
    positivity) h0
  have h2 : ∀ O ⊆ D, (∏ e ∈ D, if e ∈ O then oddsProb a e else 1 - oddsProb a e) *
      clusterFactor G S ∅ O = c * colourWeight G S a O := fun O hO ↦ by
    have h3 : (∏ e ∈ D, if e ∈ O then oddsProb a e else 1 - oddsProb a e) =
        (∏ e ∈ D, (1 - oddsProb a e)) * oddsWeight a O := by
      rw [oddsWeight, ← inter_eq_right.2 hO, ← prod_ite_mem, ← prod_mul_distrib]
      refine prod_congr rfl fun e _ ↦ ?_
      have := ha e
      by_cases he : e ∈ O
      · by_cases heD : e ∈ D
        · rw [ite_eq_left he, ite_eq_left (mem_inter.2 ⟨heD, he⟩), h1, oddsProb]
          field_simp
        · exact (heD (hO he)).elim
      · rw [ite_eq_right he, ite_eq_right fun h ↦ he (mem_inter.1 h).2, mul_one]
    have h4 : clusterFactor G S ∅ O = (colourCount G S O : ℝ) := rfl
    rw [h3, h4, hc, colourWeight]
    field_simp
  have key : ∀ F : Finset E → ℝ, ∑ O, F O * FactorClusters.weight (clusterFactor G S ∅)
      (SpinClusters.outerValues D (oddsProb a) ∅) O =
        c * ∑ O ∈ D.powerset, F O * colourWeight G S a O := fun F ↦ by
    rw [FactorClusters.sum_outerValues, mul_sum]
    refine sum_congr rfl fun O hO ↦ ?_
    rw [empty_sdiff, union_empty, h2 O (mem_powerset.1 hO)]
    ring
  have h3 := key fun _ ↦ 1
  simp only [one_mul] at h3
  have h4 := FactorClusters.sum_weight_pos_of_mem (f := clusterFactor G S ∅)
    (allowed_nonneg ha D) (allowed_le_one ha D)
  rw [h3] at h4
  have h5 : ∑ O ∈ D.powerset, colourWeight G S a O ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at h4
    exact lt_irrefl _ h4
  rw [FactorClusters.mean, key, h3, mul_div_mul_left _ _ hc0, div_mul_cancel₀ _ h5]

/-- **One bond divides the number of the functions by at most `q`.** -/
theorem le_ratio_clusterFactor {e : E} {x y : V} (he : ∀ v, v ∈ S e ↔ v = x ∨ v = y)
    (O : Finset E) : (Nat.card G : ℝ)⁻¹ ≤ FactorClusters.ratio (clusterFactor G S ∅) e O := by
  have hq : (1 : ℝ) ≤ Nat.card G := Nat.one_le_cast.2 Nat.card_pos
  have hpos := (clusterFactor G S ∅).pos O
  have hpos' := (clusterFactor G S ∅).pos (insert e O)
  by_cases h : Reach S O {x} y
  · have h1 : clusterFactor G S ∅ (insert e O) = clusterFactor G S ∅ O :=
      congrArg (Nat.cast : ℕ → ℝ) (card_comp_insert_of_reach (fun v hv ↦ (he v).1 hv) h)
    rw [FactorClusters.ratio, h1, div_self hpos.ne']
    exact inv_le_one_of_one_le₀ hq
  · have h1 := congrArg (Nat.cast : ℕ → ℝ) (card_comp_insert_of_not_reach (G := G) (B := ∅) he h
      fun b hb ↦ (notMem_empty b hb).elim)
    push_cast at h1
    have h2 : clusterFactor G S ∅ O = Nat.card G * clusterFactor G S ∅ (insert e O) := h1.symm
    rw [FactorClusters.ratio, h2, div_mul_cancel_right₀ hpos'.ne']

open scoped Classical in
/-- **Two joined sets.** The bonds in `F` join `b` to `u`, those in `F'` join `b'` to `v`. The
number `s e` is a lower bound for the probability that `e` is open, given the others. -/
theorem sum_joined_sets_le (ha : ∀ e, 0 ≤ a e) (hS : ∀ e, ∃ x y, ∀ v, v ∈ S e ↔ v = x ∨ v = y)
    {s : E → ℝ} (hs0 : ∀ e, 0 ≤ s e) (hs1 : ∀ e, s e ≤ 1)
    (hs : ∀ e, s e * (Nat.card G + a e) ≤ a e) {D₀ : Finset E} {b b' : Finset V} {u v : V}
    {F F' : Finset E} (hFD : F ⊆ D₀) (hFD' : F' ⊆ D₀) (hF : ∀ x ∈ b, Reach S F {u} x)
    (hF' : ∀ y ∈ b', Reach S F' {v} y) {D : Finset E} (hD : D ⊆ D₀) :
    (∏ e ∈ F, s e) * (∏ e ∈ F', s e) *
        ∑ O ∈ D.powerset with ∃ x ∈ b, ∃ y ∈ b', Reach S O {x} y, colourWeight G S a O ≤
      FactorClusters.mean (clusterFactor G S ∅) (SpinClusters.outerValues D₀ (oddsProb a) ∅)
          (fun O ↦ if Reach S O {u} v then 1 else 0) * ∑ O ∈ D.powerset, colourWeight G S a O := by
  have hq : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  let J : Finset E → ℝ := fun O ↦ if ∃ x ∈ b, ∃ y ∈ b', Reach S O {x} y then 1 else 0
  have hJ0 : ∀ O, 0 ≤ J O := fun O ↦ by simp only [J]; split_ifs <;> norm_num
  have hJ : Monotone J := fun O O' h ↦ by
    simp only [J]
    by_cases h1 : ∃ x ∈ b, ∃ y ∈ b', Reach S O {x} y
    · obtain ⟨x, hx, y, hy, h2⟩ := h1
      rw [ite_eq_left ⟨x, hx, y, hy, h2⟩, ite_eq_left ⟨x, hx, y, hy, h2.mono h⟩]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  set μ := SpinClusters.outerValues D₀ (oddsProb a) ∅ with hμ
  have hμ0 := allowed_nonneg ha D₀
  have hμ1 := allowed_le_one ha D₀
  have hsμ : ∀ e ∈ D₀, s e * (μ e * (Nat.card G : ℝ)⁻¹ + (1 - μ e)) ≤ μ e * (Nat.card G : ℝ)⁻¹ :=
    fun e he ↦ by
      have h1 : μ e = a e / (1 + a e) := by
        rw [hμ, SpinClusters.outerValues, ite_eq_left he, oddsProb]
      have h2 : 0 < 1 + a e := by linarith [ha e]
      rw [h1, ← sub_nonneg]
      have h3 : a e / (1 + a e) * (Nat.card G : ℝ)⁻¹ - s e * (a e / (1 + a e) *
          (Nat.card G : ℝ)⁻¹ + (1 - a e / (1 + a e))) =
            (a e - s e * (Nat.card G + a e)) / ((1 + a e) * Nat.card G) := by
        field_simp
        ring
      rw [h3]
      exact div_nonneg (sub_nonneg.2 (hs e)) (by positivity)
  have hκ : ∀ e O, (Nat.card G : ℝ)⁻¹ ≤ FactorClusters.ratio (clusterFactor G S ∅) e O :=
    fun e O ↦ by
      obtain ⟨x, y, he⟩ := hS e
      exact le_ratio_clusterFactor he O
  -- the two sets of bonds one after the other
  have h1 := FactorClusters.prod_mul_mean_le (f := clusterFactor G S ∅) hμ0 hμ1 (inv_pos.2 hq) F'
    (fun e _ ↦ hκ e) (fun e _ ↦ hs0 e) (fun e he ↦ hsμ e (hFD' he)) (fun e _ ↦ hs1 e) hJ0 hJ
  have h2 := FactorClusters.prod_mul_mean_le (f := clusterFactor G S ∅) hμ0 hμ1 (inv_pos.2 hq) F
    (fun e _ ↦ hκ e) (fun e _ ↦ hs0 e) (fun e he ↦ hsμ e (hFD he)) (fun e _ ↦ hs1 e)
    (F := fun O ↦ if F' ⊆ O then J O else 0) (fun O ↦ by split_ifs; exacts [hJ0 O, le_rfl])
    fun O O' h ↦ by
      beta_reduce
      by_cases h3 : F' ⊆ O
      · rw [ite_eq_left h3, ite_eq_left (h3.trans h)]; exact hJ h
      · rw [ite_eq_right h3]; split_ifs; exacts [hJ0 O', le_rfl]
  have h3 : FactorClusters.mean (clusterFactor G S ∅) μ
      (fun O ↦ if F ⊆ O then if F' ⊆ O then J O else 0 else 0) ≤
        FactorClusters.mean (clusterFactor G S ∅) μ fun O ↦ if Reach S O {u} v then 1 else 0 := by
    refine FactorClusters.mean_mono hμ0 hμ1 fun O ↦ ?_
    by_cases h4 : F ⊆ O
    · by_cases h5 : F' ⊆ O
      · rw [ite_eq_left h4, ite_eq_left h5]
        simp only [J]
        split_ifs with h6 h7 h7
        · exact le_rfl
        · obtain ⟨x, hx, y, hy, h8⟩ := h6
          exact (h7 (((hF x hx).mono h4).trans (h8.trans ((hF' y hy).mono h5).symm))).elim
        · exact zero_le_one
        · exact le_rfl
      · rw [ite_eq_left h4, ite_eq_right h5]; split_ifs <;> norm_num
    · rw [ite_eq_right h4]; split_ifs <;> norm_num
  have h4 : FactorClusters.mean (clusterFactor G S ∅)
      (SpinClusters.outerValues D (oddsProb a) ∅) J ≤
        FactorClusters.mean (clusterFactor G S ∅) μ J :=
    FactorClusters.mean_le_mean (allowed_nonneg ha D) hμ1 (allowed_mono ha hD) hJ
  have h5 := mean_mul_sum_colourWeight (G := G) (S := S) ha D J
  have h6 : ∑ O ∈ D.powerset, J O * colourWeight G S a O =
      ∑ O ∈ D.powerset with ∃ x ∈ b, ∃ y ∈ b', Reach S O {x} y, colourWeight G S a O := by
    rw [sum_filter]
    refine sum_congr rfl fun O _ ↦ ?_
    simp only [J]
    split_ifs <;> simp
  have hZ : 0 ≤ ∑ O ∈ D.powerset, colourWeight G S a O :=
    sum_nonneg fun O _ ↦ colourWeight_nonneg ha O
  have hP : 0 ≤ (∏ e ∈ F, s e) * ∏ e ∈ F', s e :=
    mul_nonneg (prod_nonneg fun e _ ↦ hs0 e) (prod_nonneg fun e _ ↦ hs0 e)
  rw [← h6, ← h5, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hZ
  refine (mul_le_mul_of_nonneg_left h4 hP).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h1 (prod_nonneg fun e _ ↦ hs0 e)).trans (h2.trans h3)

end HomogeneousClusters

end LGT

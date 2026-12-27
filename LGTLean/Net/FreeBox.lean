/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.WiredShell

/-!
# The law in a box lies between the free and the wired one

Let a random subset `O` of a finite set `E` have the weight `∏_{e ∈ O} a e · #{g ∈ D | g ∈ K e for
e ∈ O}` (`LGT.RandomCluster.weight`), and let `J ⊆ E`, a *box*. The law of `O ∩ J`, given the part
`O'` of `O` outside of `J`, is of the same kind, on the set `J` and with a smaller subgroup
(`LGT.RandomCluster.weight_union`). A smaller subgroup makes increasing events more probable, so

* `LGT.RandomCluster.boxMean_le_given`, `LGT.RandomCluster.given_le_boxMean`: **whatever is outside,
  the mean of an increasing function in the box is at least the one with the free boundary and at
  most the one with the wired boundary.** *Free* is the subgroup `D` itself, and *wired* a subgroup
  of `D` that is contained in all `K e`, `e ∉ J`.
* `LGT.RandomCluster.boxMean_le_mean`, `LGT.RandomCluster.mean_le_boxMean`: the same without a
  condition.
* `LGT.RandomCluster.mean_eq_of_free_factor`: the elements of the group that no `K e` sees can be
  left out, such as the spins far from a box.
* `LGT.RandomCluster.sum_mean_le_add`: **a boundary changes the sum of the means of local
  increasing functions little if the couplings change a little.** All `a e` are proportional to
  `e^t`. If the smaller subgroup costs at most the factor `Q ^ (C + κ)`, `κ` the number of the
  closed bonds in a set `F` with the mean `Y`, the sum with the smaller subgroup at `t₁` is at most
  that with the larger one at `t₂` plus `k (C + Y) log Q / (t₂ - t₁)`. For a box in space and time
  the cost is of the order of its boundary, and the number of the places that of its volume.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.DecisionTree

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  {K : E → Subgroup 𝒢} {D D' : Subgroup 𝒢} {a : E → ℝ} {J : Finset E}

/-- A subset of the box as a subset of `E`. -/
def ofBox (I : Finset J) : Finset E := I.map (Function.Embedding.subtype _)

theorem mem_ofBox {I : Finset J} {e : E} : e ∈ ofBox I ↔ ∃ h : e ∈ J, (⟨e, h⟩ : J) ∈ I := by
  simp [ofBox]

theorem ofBox_mono {I I' : Finset J} (h : I ⊆ I') : ofBox I ⊆ ofBox I' := map_subset_map.2 h

variable (K a D) in
/-- **The mean in the box** of a function of the elements of the box, for the subgroup `D`. -/
def boxMean (J : Finset E) (f : Finset E → ℝ) : ℝ :=
  mean (weight (fun e : J ↦ K e) (fun e : J ↦ a e) D) fun I ↦ f (ofBox I)

/-- **The weight, given the part outside of the box.** -/
theorem weight_union {O : Finset E} (hO : Disjoint O J) (I : Finset J) :
    weight K a D (O ∪ ofBox I) =
      (∏ e ∈ O, a e) * weight (fun e : J ↦ K e) (fun e : J ↦ a e) (comp K D O) I := by
  have h1 : Disjoint O (ofBox I) := disjoint_left.2 fun e he he' ↦
    disjoint_left.1 hO he (mem_ofBox.1 he').1
  have h2 : comp K D (O ∪ ofBox I) = comp (fun e : J ↦ K e) (comp K D O) I := by
    ext g
    simp only [mem_comp, mem_union]
    refine ⟨fun h ↦ ⟨⟨h.1, fun e he ↦ h.2 e (.inl he)⟩, fun e he ↦
      h.2 e (.inr (mem_ofBox.2 ⟨e.property, he⟩))⟩, fun h ↦ ⟨h.1.1, fun e he ↦ ?_⟩⟩
    rcases he with he | he
    · exact h.1.2 e he
    · obtain ⟨h3, h4⟩ := mem_ofBox.1 he
      exact h.2 ⟨e, h3⟩ h4
  rw [weight, weight, h2, prod_union h1, ofBox, prod_map]
  exact mul_assoc _ _ _

/-- The sum over the subsets, by the parts outside of the box and in it. -/
theorem sum_eq_sum_box (F : Finset E → ℝ) :
    ∑ O, F O = ∑ O ∈ Jᶜ.powerset, ∑ I : Finset J, F (O ∪ ofBox I) := by
  classical
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ ↦ p.1 ∪ ofBox p.2)
    (fun O _ ↦ (O \ J, univ.filter fun e : J ↦ (e : E) ∈ O)) (fun _ _ ↦ mem_univ _)
      (fun O _ ↦ mem_product.2 ⟨mem_powerset.2 fun e he ↦ mem_compl.2 (mem_sdiff.1 he).2,
        mem_univ _⟩) (fun p hp ↦ ?_) (fun O _ ↦ ?_) fun _ _ ↦ rfl
  · have h1 := mem_powerset.1 (mem_product.1 hp).1
    refine Prod.ext ?_ ?_
    · ext e
      simp only [mem_sdiff, mem_union, mem_ofBox]
      refine ⟨fun h ↦ h.1.resolve_right fun h2 ↦ h.2 h2.1, fun h ↦ ⟨.inl h, mem_compl.1 (h1 h)⟩⟩
    · ext e
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_ofBox]
      refine ⟨fun h ↦ h.elim (fun h ↦ absurd e.property (mem_compl.1 (h1 h))) fun h ↦ h.2,
        fun h ↦ .inr ⟨e.property, h⟩⟩
  · ext e
    simp only [mem_union, mem_sdiff, mem_ofBox, mem_filter, mem_univ, true_and]
    by_cases h : e ∈ J <;> simp [h]

/-! ### The free and the wired boundary -/

/-- **The free boundary is the lowest one**, given any part `O` outside of the box. -/
theorem boxMean_le_given (ha : ∀ e, 0 < a e) {f : Finset E → ℝ} (hf : Monotone f)
    {O : Finset E} (hO : Disjoint O J) :
    boxMean K D a J (fun I ↦ f (O ∪ I)) * ∑ I : Finset J, weight K a D (O ∪ ofBox I) ≤
      ∑ I : Finset J, f (O ∪ ofBox I) * weight K a D (O ∪ ofBox I) := by
  have h1 := mean_le_mean (K := fun e : J ↦ K e) (a := fun e : J ↦ a e) (fun e ↦ ha e)
    (show comp K D O ≤ D from fun g hg ↦ (mem_comp.1 hg).1) (f := fun I ↦ f (O ∪ ofBox I))
      fun I I' h ↦ hf (union_subset_union_right (ofBox_mono h))
  have h2 : 0 < ∑ I, weight (fun e : J ↦ K e) (fun e : J ↦ a e) (comp K D O) I :=
    sum_pos (fun I _ ↦ weight_pos (fun e : J ↦ ha e) I) univ_nonempty
  have h3 : 0 < ∏ e ∈ O, a e := prod_pos fun e _ ↦ ha e
  simp only [weight_union hO, ← mul_sum, mul_left_comm _ (∏ e ∈ O, a e)]
  refine mul_le_mul_of_nonneg_left ?_ h3.le
  exact (le_div_iff₀ h2).1 h1

/-- **The wired boundary is the highest one**, given any part `O` outside of the box. -/
theorem given_le_boxMean (ha : ∀ e, 0 < a e) (hD : D' ≤ D) (hK : ∀ e ∉ J, D' ≤ K e)
    {f : Finset E → ℝ} (hf : Monotone f) {O : Finset E} (hO : Disjoint O J) :
    ∑ I : Finset J, f (O ∪ ofBox I) * weight K a D (O ∪ ofBox I) ≤
      boxMean K D' a J (fun I ↦ f (O ∪ I)) * ∑ I : Finset J, weight K a D (O ∪ ofBox I) := by
  have h1 := mean_le_mean (K := fun e : J ↦ K e) (a := fun e : J ↦ a e) (fun e ↦ ha e)
    (show D' ≤ comp K D O from fun g hg ↦ mem_comp.2 ⟨hD hg, fun e he ↦
      hK e (disjoint_left.1 hO he) hg⟩) (f := fun I ↦ f (O ∪ ofBox I))
      fun I I' h ↦ hf (union_subset_union_right (ofBox_mono h))
  have h2 : 0 < ∑ I, weight (fun e : J ↦ K e) (fun e : J ↦ a e) (comp K D O) I :=
    sum_pos (fun I _ ↦ weight_pos (fun e : J ↦ ha e) I) univ_nonempty
  have h3 : 0 < ∏ e ∈ O, a e := prod_pos fun e _ ↦ ha e
  simp only [weight_union hO, ← mul_sum, mul_left_comm _ (∏ e ∈ O, a e)]
  refine mul_le_mul_of_nonneg_left ?_ h3.le
  exact (div_le_iff₀ h2).1 h1

theorem union_inter_box {O : Finset E} (hO : O ∈ Jᶜ.powerset) (I : Finset J) :
    (O ∪ ofBox I) ∩ J = ofBox I ∩ J := by
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1, empty_union]
  exact disjoint_left.2 fun e he ↦ mem_compl.1 (mem_powerset.1 hO he)

/-- **The free box is below the whole system** for increasing functions of the box. -/
theorem boxMean_le_mean (ha : ∀ e, 0 < a e) {f : Finset E → ℝ} (hf : Monotone f)
    (hJ : ∀ O, f O = f (O ∩ J)) : boxMean K D a J f ≤ mean (weight K a D) f := by
  have h0 : 0 < ∑ O, weight K a D O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  rw [mean, le_div_iff₀ h0, sum_eq_sum_box (J := J), sum_eq_sum_box (J := J), mul_sum]
  refine sum_le_sum fun O hO ↦ ?_
  have h1 : ∀ I : Finset J, f (O ∪ ofBox I) = f (ofBox I) := fun I ↦ by
    rw [hJ, union_inter_box hO, ← hJ]
  have h2 := boxMean_le_given (K := K) (D := D) ha hf (O := O) (J := J)
    (disjoint_left.2 fun e he ↦ mem_compl.1 (mem_powerset.1 hO he))
  simp only [boxMean, h1] at h2 ⊢
  exact h2

/-- **The wired box is above the whole system** for increasing functions of the box. -/
theorem mean_le_boxMean (ha : ∀ e, 0 < a e) (hD : D' ≤ D) (hK : ∀ e ∉ J, D' ≤ K e)
    {f : Finset E → ℝ} (hf : Monotone f) (hJ : ∀ O, f O = f (O ∩ J)) :
    mean (weight K a D) f ≤ boxMean K D' a J f := by
  have h0 : 0 < ∑ O, weight K a D O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  rw [mean, div_le_iff₀ h0, sum_eq_sum_box (J := J), sum_eq_sum_box (J := J), mul_sum]
  refine sum_le_sum fun O hO ↦ ?_
  have h1 : ∀ I : Finset J, f (O ∪ ofBox I) = f (ofBox I) := fun I ↦ by
    rw [hJ, union_inter_box hO, ← hJ]
  have h2 := given_le_boxMean (K := K) (D := D) ha hD hK hf (O := O) (J := J)
    (disjoint_left.2 fun e he ↦ mem_compl.1 (mem_powerset.1 hO he))
  simp only [boxMean, h1] at h2 ⊢
  exact h2

/-- **A free factor does not matter.** If `D` is the product of `D'` and a subgroup `N` that is
contained in all `K e`, the means for `D` and for `D'` are equal. For a box, `N` are the spins that
belong to no bond of it. -/
theorem mean_eq_of_free_factor {N : Subgroup 𝒢} (hD : D' ⊔ N = D) (hN : Disjoint D' N)
    (hK : ∀ e, N ≤ K e) (f : Finset E → ℝ) : mean (weight K a D) f = mean (weight K a D') f := by
  have h1 : ∀ O, Nat.card (comp K D O) = Nat.card N * Nat.card (comp K D' O) := fun O ↦ by
    have hND : N ≤ D := hD ▸ le_sup_right
    have hDD : D' ≤ D := hD ▸ le_sup_left
    rw [← Nat.card_prod]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun p : N × comp K D' O ↦
      (⟨p.2.val * p.1.val, mem_comp.2 ⟨D.mul_mem (hDD (mem_comp.1 p.2.property).1)
        (hND p.1.property), fun e he ↦ (K e).mul_mem ((mem_comp.1 p.2.property).2 e he)
          (hK e p.1.property)⟩⟩ : comp K D O)) ⟨fun p p' h ↦ ?_, fun g ↦ ?_⟩)
    · have h2 : p.2.val * p.1.val = p'.2.val * p'.1.val := congrArg Subtype.val h
      have h3 : p'.2.val⁻¹ * p.2.val = p'.1.val * p.1.val⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h2, mul_inv_cancel_right]
      have h4 : p'.2.val⁻¹ * p.2.val = 1 := Subgroup.disjoint_def.1 hN
        (D'.mul_mem (D'.inv_mem (mem_comp.1 p'.2.property).1) (mem_comp.1 p.2.property).1)
          (h3 ▸ N.mul_mem p'.1.property (N.inv_mem p.1.property))
      rw [h4] at h3
      exact Prod.ext (Subtype.ext (mul_inv_eq_one.1 h3.symm).symm)
        (Subtype.ext (inv_mul_eq_one.1 h4).symm)
    · obtain ⟨h2, h3⟩ := mem_comp.1 g.property
      obtain ⟨x, hx, y, hy, h4⟩ := Subgroup.mem_sup.1 (hD.ge h2)
      refine ⟨(⟨y, hy⟩, ⟨x, mem_comp.2 ⟨hx, fun e he ↦ ?_⟩⟩), Subtype.ext h4⟩
      have h5 := (K e).mul_mem (h3 e he) ((K e).inv_mem (hK e hy))
      rwa [← h4, mul_inv_cancel_right] at h5
  have hc : (Nat.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 : ∀ O, weight K a D O = Nat.card N * weight K a D' O := fun O ↦ by
    rw [weight, weight, h1]
    push_cast
    ring
  simp only [mean, h2, mul_left_comm _ (Nat.card N : ℝ), ← mul_sum]
  exact mul_div_mul_left _ _ hc

/-! ### The two boundaries at couplings that differ a little -/

/-- **A smaller subgroup and a smaller coupling.** The `f y`, `y ∈ Y`, are increasing functions with
values in `[0, 1]` that depend on the elements of `B y` only, and every element is in at most `k` of
the sets `B y`. -/
theorem sum_mean_le_add {w : E → ℝ} (hw : ∀ e, 0 < w e) (hD : D' ≤ D) {F : Finset E} {Q C : ℕ}
    (hQ : 1 ≤ Q) (hcost : ∀ O, Nat.card (comp K D O) ≤
      Q ^ (C + #(F \ O)) * Nat.card (comp K D' O)) {t₁ t₂ y₀ : ℝ} (ht : t₁ < t₂)
    (hy : mean (weight K (expOdds w t₁) D) (fun O ↦ (#(F \ O) : ℝ)) ≤ y₀)
    {ι : Type*} (Y : Finset ι) {f : ι → Finset E → ℝ} (hf : ∀ y ∈ Y, Monotone (f y))
    (h0 : ∀ y ∈ Y, ∀ O, 0 ≤ f y O) (h1 : ∀ y ∈ Y, ∀ O, f y O ≤ 1) {B : ι → Finset E}
    (hB : ∀ y ∈ Y, ∀ O, f y O = f y (O ∩ B y)) {k : ℕ}
    (hk : ∀ e, #(Y.filter fun y ↦ e ∈ B y) ≤ k) :
    ∑ y ∈ Y, mean (weight K (expOdds w t₁) D') (f y) ≤
      ∑ y ∈ Y, mean (weight K (expOdds w t₂) D) (f y) +
        k * ((C + y₀) * Real.log Q / (t₂ - t₁)) := by
  obtain ⟨t, ⟨h2, h3⟩, h4⟩ := exists_mean_card_sub_le (K := K) hw hD hQ hcost ht hy
  have h5 := sum_mean_sub_le (K := K) (expOdds_pos hw t) hD Y (f := fun y O ↦ -1 * f y O + 1)
    (fun y hy O ↦ by linarith [h1 y hy O]) (fun y hy O ↦ by linarith [h0 y hy O]) (J := B)
    (fun y hy O ↦ by rw [hB y hy O]) hk
  have h6 : ∀ D : Subgroup 𝒢, ∀ y, mean (weight K (expOdds w t) D) (fun O ↦ -1 * f y O + 1) =
      -1 * mean (weight K (expOdds w t) D) (f y) + 1 := fun D y ↦ by
    rw [mean_add_const (weight_pos (expOdds_pos hw t)), mean_const_mul]
  simp only [h6] at h5
  have h7 : ∑ y ∈ Y, mean (weight K (expOdds w t₁) D') (f y) ≤
      ∑ y ∈ Y, mean (weight K (expOdds w t) D') (f y) :=
    sum_le_sum fun y hy ↦ mean_expOdds_mono hw D' (hf y hy) h2.le
  have h8 : ∑ y ∈ Y, mean (weight K (expOdds w t) D) (f y) ≤
      ∑ y ∈ Y, mean (weight K (expOdds w t₂) D) (f y) :=
    sum_le_sum fun y hy ↦ mean_expOdds_mono hw D (hf y hy) h3.le
  have h9 : ∑ y ∈ Y, (-1 * mean (weight K (expOdds w t) D) (f y) + 1 -
      (-1 * mean (weight K (expOdds w t) D') (f y) + 1)) =
        ∑ y ∈ Y, mean (weight K (expOdds w t) D') (f y) -
          ∑ y ∈ Y, mean (weight K (expOdds w t) D) (f y) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ ↦ by ring
  rw [h9] at h5
  have h10 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) k)
  linarith

/-- **At one place the free boundary is as good as the wired one.** If all means with the smaller
subgroup at `t₁` are at least `1 - ε`, one of those with the larger one at `t₂` is at least
`1 - ε` minus the error divided by the number of the places. -/
theorem exists_mean_ge {w : E → ℝ} (hw : ∀ e, 0 < w e) (hD : D' ≤ D) {F : Finset E} {Q C : ℕ}
    (hQ : 1 ≤ Q) (hcost : ∀ O, Nat.card (comp K D O) ≤
      Q ^ (C + #(F \ O)) * Nat.card (comp K D' O)) {t₁ t₂ y₀ : ℝ} (ht : t₁ < t₂)
    (hy : mean (weight K (expOdds w t₁) D) (fun O ↦ (#(F \ O) : ℝ)) ≤ y₀)
    {ι : Type*} {Y : Finset ι} (hY : Y.Nonempty) {f : ι → Finset E → ℝ}
    (hf : ∀ y ∈ Y, Monotone (f y)) (h0 : ∀ y ∈ Y, ∀ O, 0 ≤ f y O) (h1 : ∀ y ∈ Y, ∀ O, f y O ≤ 1)
    {B : ι → Finset E} (hB : ∀ y ∈ Y, ∀ O, f y O = f y (O ∩ B y)) {k : ℕ}
    (hk : ∀ e, #(Y.filter fun y ↦ e ∈ B y) ≤ k) {ε : ℝ}
    (hε : ∀ y ∈ Y, 1 - ε ≤ mean (weight K (expOdds w t₁) D') (f y)) :
    ∃ y ∈ Y, 1 - ε - k * ((C + y₀) * Real.log Q / (t₂ - t₁)) / #Y ≤
      mean (weight K (expOdds w t₂) D) (f y) := by
  have hY0 : (0 : ℝ) < #Y := Nat.cast_pos.2 hY.card_pos
  by_contra! h
  have h2 := sum_mean_le_add (K := K) hw hD hQ hcost ht hy Y hf h0 h1 hB hk
  have h3 := sum_lt_sum_of_nonempty hY h
  have h4 := sum_le_sum hε
  rw [sum_const, nsmul_eq_mul] at h3 h4
  have h5 : (#Y : ℝ) * (1 - ε - k * ((C + y₀) * Real.log Q / (t₂ - t₁)) / #Y) =
      #Y * (1 - ε) - k * ((C + y₀) * Real.log Q / (t₂ - t₁)) := by
    field_simp
  linarith

end LGT.RandomCluster

end

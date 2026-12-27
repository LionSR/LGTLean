/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimePeierls
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The cost of a wired set

The random clusters of `LGTLean/Net/HomogeneousClusters.lean` with a wired set `B`.

* `LGT.HomogeneousClusters.mean_eq_of_separates`: **if `B` separates the vertices outside of
  `B' ⊇ B` from the rest of `B'`, the events outside of `B'` have the same probabilities with `B`
  and with `B'` wired.** So a boundary can be a thin shell or everything behind it.
* `LGT.HomogeneousClusters.exists_mean_card_sub_le`: let all odds be proportional to `e^t`. **Then
  for some `t` between `t₁` and `t₂` the mean numbers of the open bonds with and without the wired
  set differ by at most `(C + Y) log Q / (t₂ - t₁)`**, if the wired set costs at most the factor
  `Q ^ (C + κ)`, with `κ` the number of the closed bonds in a set `F`, and `Y` bounds the mean of
  `κ`. The number of the open bonds is the derivative of the logarithm of the partition function.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.DecisionTree LGT.RandomCluster LGT.Clusters

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.HomogeneousClusters

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Type*} [CommGroup G] [Finite G] {S : E → Finset V} {a : E → ℝ}

/-! ### A separating set -/

/-- The spins that are trivial on `A`. -/
def trivOn (G : Type*) [CommGroup G] (A : Set V) : Subgroup (V → G) where
  carrier := {g | ∀ v ∈ A, g v = 1}
  one_mem' _ _ := rfl
  mul_mem' h h' v hv := by rw [Pi.mul_apply, h v hv, h' v hv, one_mul]
  inv_mem' h v hv := by rw [Pi.inv_apply, h v hv, inv_one]

theorem mem_constOn {B : Finset V} {g : V → G} :
    g ∈ constOn G B ↔ ∀ u ∈ B, ∀ v ∈ B, g u = g v := Iff.rfl

theorem mem_trivOn {A : Set V} {g : V → G} : g ∈ trivOn G A ↔ ∀ v ∈ A, g v = 1 := Iff.rfl

open scoped Classical in
/-- The spins behind a separating set. -/
theorem card_comp_eq {B B' : Finset V} (hB : B ⊆ B') (hne : B.Nonempty)
    (hsep : ∀ e, (∃ v ∈ S e, v ∉ B') → ∀ v ∈ S e, v ∈ B' → v ∈ B) (O : Finset E) :
    Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) O) =
      Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B') O) *
        Nat.card (comp (fun e ↦ constOn G (S e)) (trivOn G {v | v ∈ B' → v ∈ B}) O) := by
  obtain ⟨b, hb⟩ := hne
  rw [← Nat.card_prod]
  set π : (V → G) → V → G := fun s v ↦ if v ∈ B' then s b else s v with hπ
  have hπ1 : ∀ s ∈ constOn G B, ∀ v, (v ∈ B' → v ∈ B) → π s v = s v := fun s hs v hv ↦ by
    simp only [hπ]
    split_ifs with h
    · exact hs b hb v (hv h)
    · rfl
  have hπc : ∀ s ∈ comp (fun e ↦ constOn G (S e)) (constOn G B) O,
      π s ∈ comp (fun e ↦ constOn G (S e)) (constOn G B') O := fun s hs ↦ by
    rw [mem_comp] at hs ⊢
    refine ⟨fun u hu v hv ↦ by simp [hπ, hu, hv], fun e he u hu v hv ↦ ?_⟩
    by_cases h : ∃ v ∈ S e, v ∉ B'
    · rw [hπ1 s hs.1 u (hsep e h u hu), hπ1 s hs.1 v (hsep e h v hv)]
      exact hs.2 e he u hu v hv
    · push Not at h
      simp [hπ, h u hu, h v hv]
  have hle : comp (fun e ↦ constOn G (S e)) (constOn G B') O ≤
      comp (fun e ↦ constOn G (S e)) (constOn G B) O := comp_mono (constOn_anti G hB) subset_rfl
  refine Nat.card_congr
    { toFun s := (⟨π s, hπc s s.property⟩, ⟨s * (π s)⁻¹, ?_⟩)
      invFun p := ⟨p.1 * p.2, ?_⟩
      left_inv s := ?_
      right_inv p := ?_ }
  · have h1 := mul_mem s.property (inv_mem (hle (hπc s s.property)))
    rw [mem_comp] at h1 ⊢
    refine ⟨fun v hv ↦ ?_, h1.2⟩
    rw [Pi.mul_apply, Pi.inv_apply, hπ1 s (mem_comp.1 s.property).1 v hv, mul_inv_cancel]
  · have h1 := mem_comp.1 p.2.property
    refine mul_mem (hle p.1.property) (mem_comp.2 ⟨fun u hu v hv ↦ ?_, h1.2⟩)
    rw [h1.1 u fun _ ↦ hu, h1.1 v fun _ ↦ hv]
  · exact Subtype.ext (by simp)
  · have h1 := mem_comp.1 p.2.property
    have h2 := mem_comp.1 p.1.property
    have h3 : π (p.1 * p.2) = p.1 := funext fun v ↦ by
      simp only [hπ, Pi.mul_apply]
      split_ifs with h
      · rw [h1.1 b fun _ ↦ hb, mul_one]
        exact h2.1 b (hB hb) v h
      · rw [h1.1 v fun h' ↦ absurd h' h, mul_one]
    refine Prod.ext (Subtype.ext h3) (Subtype.ext ?_)
    change (p.1 : V → G) * p.2 * (π (p.1 * p.2))⁻¹ = p.2
    rw [h3, mul_comm (p.1 : V → G), mul_inv_cancel_right]

/-- A sum over the sets of bonds of a product of functions of two complementary parts. -/
theorem sum_inter_mul_sdiff (J : Finset E) (g h : Finset E → ℝ) :
    ∑ O, g (O ∩ J) * h (O \ J) = (∑ A ∈ J.powerset, g A) * ∑ A ∈ Jᶜ.powerset, h A := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun O ↦ (O ∩ J, O \ J)) (fun p ↦ p.1 ∪ p.2) ?_ (fun _ _ ↦ mem_univ _) ?_ ?_
    fun _ _ ↦ rfl
  · intro O _
    refine mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 fun e he ↦ ?_⟩
    exact mem_compl.2 (mem_sdiff.1 he).2
  · intro O _
    ext e
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_powerset] at h1 h2
    have h3 : ∀ e ∈ p.2, e ∉ J := fun e he ↦ mem_compl.1 (h2 he)
    refine Prod.ext ?_ ?_
    · ext e
      simp only [mem_inter, mem_union]
      exact ⟨fun h ↦ h.1.resolve_right fun h' ↦ h3 e h' h.2, fun h ↦ ⟨.inl h, h1 h⟩⟩
    · ext e
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h ↦ h.1.resolve_left fun h' ↦ h.2 (h1 h'), fun h ↦ ⟨.inr h, h3 e h⟩⟩

open scoped Classical in
/-- **A separating set is as good as everything behind it.** `f` is a function of the bonds with an
end outside of `B'`. -/
theorem mean_eq_of_separates (ha : ∀ e, 0 < a e) {B B' : Finset V} (hB : B ⊆ B')
    (hne : B.Nonempty) (hsep : ∀ e, (∃ v ∈ S e, v ∉ B') → ∀ v ∈ S e, v ∈ B' → v ∈ B)
    {f : Finset E → ℝ} (hf : ∀ O, f O = f (O ∩ univ.filter fun e ↦ ∃ v ∈ S e, v ∉ B')) :
    mean (clusterWeight G S a B) f = mean (clusterWeight G S a B') f := by
  set J : Finset E := univ.filter fun e ↦ ∃ v ∈ S e, v ∉ B' with hJ
  set K : E → Subgroup (V → G) := fun e ↦ constOn G (S e) with hK
  set c : Finset E → ℝ := fun O ↦ Nat.card (comp K (constOn G B') O) with hc
  set N : Finset E → ℝ := fun O ↦ Nat.card (comp K (trivOn G {v | v ∈ B' → v ∈ B}) O) with hN
  have hprod : ∀ O : Finset E, ∏ e ∈ O, a e = (∏ e ∈ O ∩ J, a e) * ∏ e ∈ O \ J, a e := fun O ↦
    (prod_inter_mul_prod_sdiff O J a).symm
  have hc1 : ∀ O, c O = c (O ∩ J) := fun O ↦ by
    refine congrArg (fun H : Subgroup (V → G) ↦ (Nat.card H : ℝ)) ?_
    ext g
    simp only [mem_comp, mem_inter]
    refine and_congr_right fun h1 ↦ ⟨fun h e he ↦ h e he.1, fun h e he ↦ ?_⟩
    by_cases h2 : e ∈ J
    · exact h e ⟨he, h2⟩
    · have h3 : ∀ v ∈ S e, v ∈ B' := by simpa [hJ] using h2
      exact fun u hu v hv ↦ h1 u (h3 u hu) v (h3 v hv)
  have hN1 : ∀ O, N O = N (O \ J) := fun O ↦ by
    refine congrArg (fun H : Subgroup (V → G) ↦ (Nat.card H : ℝ)) ?_
    ext g
    simp only [mem_comp, mem_sdiff]
    refine and_congr_right fun h1 ↦ ⟨fun h e he ↦ h e he.1, fun h e he ↦ ?_⟩
    by_cases h2 : e ∈ J
    · have h3 := hsep e (by simpa [hJ] using h2)
      exact fun u hu v hv ↦ by rw [h1 u (h3 u hu), h1 v (h3 v hv)]
    · exact h e ⟨he, h2⟩
  have hw : ∀ f : Finset E → ℝ, (∀ O, f O = f (O ∩ J)) →
      ∑ O, f O * clusterWeight G S a B O = (∑ A ∈ J.powerset, f A * ((∏ e ∈ A, a e) * c A)) *
        ∑ A ∈ Jᶜ.powerset, (∏ e ∈ A, a e) * N A := fun f hf ↦ by
    rw [← sum_inter_mul_sdiff]
    refine sum_congr rfl fun O _ ↦ ?_
    have h1 : clusterWeight G S a B O = (∏ e ∈ O, a e) * (c O * N O) := by
      rw [clusterWeight, weight, card_comp_eq hB hne hsep, Nat.cast_mul]
    rw [h1, hprod, hc1 O, hN1 O, hf O]
    ring
  have hw' : ∀ f : Finset E → ℝ, (∀ O, f O = f (O ∩ J)) →
      ∑ O, f O * clusterWeight G S a B' O = (∑ A ∈ J.powerset, f A * ((∏ e ∈ A, a e) * c A)) *
        ∑ A ∈ Jᶜ.powerset, ∏ e ∈ A, a e := fun f hf ↦ by
    rw [← sum_inter_mul_sdiff]
    refine sum_congr rfl fun O _ ↦ ?_
    have h1 : clusterWeight G S a B' O = (∏ e ∈ O, a e) * c O := rfl
    rw [h1, hprod, hc1 O, hf O]
    ring
  have h1 := hw (fun _ ↦ 1) fun _ ↦ rfl
  have h1' := hw' (fun _ ↦ 1) fun _ ↦ rfl
  simp only [one_mul] at h1 h1'
  have hp : 0 < ∑ A ∈ Jᶜ.powerset, (∏ e ∈ A, a e) * N A :=
    sum_pos (fun A _ ↦ mul_pos (prod_pos fun e _ ↦ ha e) (Nat.cast_pos.2 Nat.card_pos))
      ⟨∅, empty_mem_powerset _⟩
  have hp' : 0 < ∑ A ∈ Jᶜ.powerset, ∏ e ∈ A, a e :=
    sum_pos (fun A _ ↦ prod_pos fun e _ ↦ ha e) ⟨∅, empty_mem_powerset _⟩
  rw [mean, mean, h1, h1', hw f hf, hw' f hf, mul_div_mul_right _ _ hp.ne',
    mul_div_mul_right _ _ hp'.ne']

/-! ### The free energy of a wired set -/

/-- The odds along the curve. -/
def expOdds (w : E → ℝ) (t : ℝ) (e : E) : ℝ := w e * Real.exp t

theorem clusterWeight_expOdds (w : E → ℝ) (t : ℝ) (B : Finset V) (O : Finset E) :
    clusterWeight G S (expOdds w t) B O = Real.exp (t * #O) * clusterWeight G S w B O := by
  simp only [clusterWeight, weight, expOdds, prod_mul_distrib, prod_const]
  rw [mul_comm t, Real.exp_natCast_mul]
  ring

variable {w : E → ℝ}

theorem expOdds_pos (hw : ∀ e, 0 < w e) (t : ℝ) (e : E) : 0 < expOdds w t e :=
  mul_pos (hw e) (Real.exp_pos t)

/-- **The mean number of the open bonds is a derivative.** -/
theorem hasDerivAt_log_sum (hw : ∀ e, 0 < w e) (B : Finset V) (t : ℝ) :
    HasDerivAt (fun t ↦ Real.log (∑ O, clusterWeight G S (expOdds w t) B O))
      (mean (clusterWeight G S (expOdds w t) B) fun O ↦ (#O : ℝ)) t := by
  have h1 : ∀ O ∈ (univ : Finset (Finset E)), HasDerivAt
      (fun t ↦ clusterWeight G S (expOdds w t) B O)
        (#O * clusterWeight G S (expOdds w t) B O) t := fun O _ ↦ by
    simp only [clusterWeight_expOdds]
    refine (((hasDerivAt_mul_const (#O : ℝ)).exp).mul_const _).congr_deriv ?_
    ring
  exact (HasDerivAt.fun_sum h1).log
    (sum_pos (fun O _ ↦ clusterWeight_pos (expOdds_pos hw t) B O) univ_nonempty).ne'

/-- **The wired set changes the mean number of the open bonds little, somewhere on the curve.** -/
theorem exists_mean_card_sub_le (hw : ∀ e, 0 < w e) {B : Finset V} {F : Finset E} {Q C : ℕ}
    (hQ : 1 ≤ Q) (hcost : ∀ O, Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G ∅) O) ≤
      Q ^ (C + #(F \ O)) * Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) O))
    {t₁ t₂ Y : ℝ} (ht : t₁ < t₂)
    (hY : mean (clusterWeight G S (expOdds w t₁) ∅) (fun O ↦ (#(F \ O) : ℝ)) ≤ Y) :
    ∃ t ∈ Set.Ioo t₁ t₂, mean (clusterWeight G S (expOdds w t) B) (fun O ↦ (#O : ℝ)) -
      mean (clusterWeight G S (expOdds w t) ∅) (fun O ↦ (#O : ℝ)) ≤
        (C + Y) * Real.log Q / (t₂ - t₁) := by
  set Z : Finset V → ℝ → ℝ := fun B t ↦ ∑ O, clusterWeight G S (expOdds w t) B O with hZ
  have hZ0 : ∀ B t, 0 < Z B t := fun B t ↦
    sum_pos (fun O _ ↦ clusterWeight_pos (expOdds_pos hw t) B O) univ_nonempty
  have hd : ∀ t, HasDerivAt (fun t ↦ Real.log (Z B t) - Real.log (Z ∅ t))
      (mean (clusterWeight G S (expOdds w t) B) (fun O ↦ (#O : ℝ)) -
        mean (clusterWeight G S (expOdds w t) ∅) (fun O ↦ (#O : ℝ))) t := fun t ↦
    (hasDerivAt_log_sum hw B t).sub (hasDerivAt_log_sum hw ∅ t)
  obtain ⟨t, htm, h1⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t _ ↦ hd t
  refine ⟨t, htm, h1.trans_le (div_le_div_of_nonneg_right ?_ (sub_pos.2 ht).le)⟩
  -- the wired set decreases the partition function
  have h2 : Real.log (Z B t₂) ≤ Real.log (Z ∅ t₂) :=
    Real.log_le_log (hZ0 B t₂) (sum_le_sum fun O _ ↦ by
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_)
        (prod_nonneg fun e _ ↦ (expOdds_pos hw t₂ e).le)
      exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective
        (comp_mono (constOn_anti G (empty_subset B)) subset_rfl)))
  -- and not by much
  have hq0 : 0 ≤ Real.log Q := Real.log_nonneg (Nat.one_le_cast.2 hQ)
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  set W := clusterWeight G S (expOdds w t₁) ∅ with hW
  set m := mean W fun O ↦ (#(F \ O) : ℝ) with hm
  have h3 : Real.exp (-((C + m) * Real.log Q)) * Z ∅ t₁ ≤ Z B t₁ := by
    have h4 : ∀ O, Real.exp (-((C + m) * Real.log Q)) *
        (1 - Real.log Q * (#(F \ O) - m)) * W O ≤ clusterWeight G S (expOdds w t₁) B O :=
      fun O ↦ by
        have h5 : W O ≤ (Q : ℝ) ^ (C + #(F \ O)) * clusterWeight G S (expOdds w t₁) B O := by
          rw [hW, clusterWeight, clusterWeight, weight, weight, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcost O)
            (prod_nonneg fun e _ ↦ (expOdds_pos hw t₁ e).le)
        have h6 : (Q : ℝ) ^ (C + #(F \ O)) = Real.exp ((C + #(F \ O)) * Real.log Q) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hQ0]
          push_cast
          ring_nf
        have h7 : Real.exp (-((C + #(F \ O)) * Real.log Q)) * W O ≤
            clusterWeight G S (expOdds w t₁) B O := by
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← h6]
          exact h5
        refine le_trans (mul_le_mul_of_nonneg_right ?_
          (clusterWeight_pos (expOdds_pos hw t₁) ∅ O).le) h7
        have h8 := Real.add_one_le_exp (-(Real.log Q * (#(F \ O) - m)))
        calc _ ≤ Real.exp (-((C + m) * Real.log Q)) *
              Real.exp (-(Real.log Q * (#(F \ O) - m))) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; ring_nf
    refine le_trans (le_of_eq ?_) (sum_le_sum fun O _ ↦ h4 O)
    have h9 : ∑ O, (#(F \ O) : ℝ) * W O = m * Z ∅ t₁ := by
      rw [hm, mean, div_mul_cancel₀ _ (hZ0 ∅ t₁).ne']
    have h10 : ∀ O, Real.exp (-((C + m) * Real.log Q)) * (1 - Real.log Q * (#(F \ O) - m)) * W O =
        Real.exp (-((C + m) * Real.log Q)) * ((1 + Real.log Q * m) * W O -
          Real.log Q * (#(F \ O) * W O)) := fun O ↦ by ring
    rw [sum_congr rfl fun O _ ↦ h10 O, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, h9]
    change _ = _ * ((1 + Real.log Q * m) * Z ∅ t₁ - _)
    ring
  have h11 := Real.log_le_log (mul_pos (Real.exp_pos _) (hZ0 ∅ t₁)) h3
  rw [Real.log_mul (Real.exp_pos _).ne' (hZ0 ∅ t₁).ne', Real.log_exp] at h11
  have h12 : (C + m) * Real.log Q ≤ (C + Y) * Real.log Q :=
    mul_le_mul_of_nonneg_right (by linarith) hq0
  linarith

/-- **What a wired set costs.** If every vertex of `B` is joined to `P` by bonds in `F`, the cost is
one factor for each vertex of `P` and one for each closed bond in `F`. -/
theorem card_comp_wired_le {Q : ℕ} (hQ : Nat.card G ≤ Q) {B P : Finset V}
    {F : Finset E} (hP : ∀ v ∈ B, Reach S F P v) (hidx : ∀ e, (constOn G (S e)).index ≤ Q)
    (O : Finset E) :
    Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G ∅) O) ≤
      Q ^ (#P + #(F \ O)) * Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) O) := by
  classical
  set K : E → Subgroup (V → G) := fun e ↦ constOn G (S e) with hK
  have h1 : ∀ A : Finset E, Nat.card (comp K (constOn G ∅) O) ≤
      Q ^ #A * Nat.card (comp K (constOn G ∅) (A ∪ O)) := fun A ↦ by
    induction A using Finset.induction_on with
    | empty => simp
    | insert e A he ih =>
      rw [card_insert_of_notMem he, pow_succ, mul_assoc, insert_union]
      exact ih.trans (Nat.mul_le_mul_left _ (card_comp_le hidx e _))
  -- the spins that are trivial on `P`
  set D : Subgroup (V → G) := trivOn G (P : Set V) with hD
  have h2 : D.index ≤ Q ^ #P := by
    set φ : (V → G) →* (P → G) :=
      { toFun g v := g v, map_one' := rfl, map_mul' _ _ := rfl } with hφ
    have h3 : D = φ.ker := by
      ext g
      rw [hD, mem_trivOn, MonoidHom.mem_ker]
      exact ⟨fun h ↦ funext fun v ↦ h v v.property, fun h v hv ↦ congrFun h ⟨v, hv⟩⟩
    rw [h3, Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective (Subtype.val : φ.range → P → G)
      Subtype.val_injective).trans ?_
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := P), Fintype.card_coe]
    exact Nat.pow_le_pow_left hQ _
  set H := comp K (constOn G ∅) (F \ O ∪ O) with hH
  have h3 : Nat.card H ≤ Q ^ #P * Nat.card (H ⊓ D : Subgroup (V → G)) := by
    have h4 := card_mul_card_le (H := H) (H' := D) (K := ⊤) le_top le_top
    rw [Subgroup.card_top, ← Subgroup.card_mul_index D] at h4
    refine Nat.le_of_mul_le_mul_right (h4.trans ?_) (Nat.card_pos (α := D))
    calc _ = D.index * Nat.card (H ⊓ D : Subgroup (V → G)) * Nat.card D := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  have h5 : H ⊓ D ≤ comp K (constOn G B) O := fun g hg ↦ by
    obtain ⟨h6, h7⟩ := Subgroup.mem_inf.1 hg
    rw [hH, mem_comp] at h6
    have h8 : ∀ v, Reach S F P v → g v = 1 := fun v hv ↦ by
      induction hv with
      | start hv => exact h7 _ hv
      | step _ he hu hw ih =>
        rw [← ih]
        refine h6.2 _ ?_ _ hw _ hu
        simp only [mem_union, mem_sdiff]
        tauto
    exact mem_comp.2 ⟨fun u hu v hv ↦ by rw [h8 u (hP u hu), h8 v (hP v hv)],
      fun e he ↦ h6.2 e (mem_union_right _ he)⟩
  calc _ ≤ Q ^ #(F \ O) * Nat.card H := h1 _
    _ ≤ Q ^ #(F \ O) * (Q ^ #P * Nat.card (comp K (constOn G B) O)) :=
      Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_left _
        (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h5))))
    _ = _ := by rw [pow_add]; ring

/-! ### From the mean number of the open bonds to a connection -/

open scoped Classical in
/-- Only the bonds with an end outside of the target are used. -/
theorem reach_iff_inter {O J : Finset E} {b : Finset V} {x : V}
    (hJ : ∀ e, (∃ v ∈ S e, v ∉ b) → e ∈ J) : Reach S O b x ↔ Reach S (O ∩ J) b x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono inter_subset_left⟩
  induction h with
  | start h => exact .start h
  | @step u v e _ he hu hv ih =>
    by_cases h : v ∈ b
    · exact .start h
    · exact .step ih (mem_inter.2 ⟨he, hJ e ⟨v, hv, h⟩⟩) hu hv

theorem mean_add_const (ha : ∀ e, 0 < a e) (B : Finset V) (f : Finset E → ℝ) (c : ℝ) :
    mean (clusterWeight G S a B) (fun O ↦ f O + c) = mean (clusterWeight G S a B) f + c := by
  have h : 0 < ∑ O, clusterWeight G S a B O :=
    sum_pos (fun O _ ↦ clusterWeight_pos ha B O) univ_nonempty
  simp only [mean, add_mul, sum_add_distrib, ← mul_sum]
  rw [add_div, mul_div_cancel_right₀ _ h.ne']

theorem mean_sub (B : Finset V) (f f' : Finset E → ℝ) :
    mean (clusterWeight G S a B) (fun O ↦ f O - f' O) =
      mean (clusterWeight G S a B) f - mean (clusterWeight G S a B) f' := by
  simp only [mean, sub_mul, sum_sub_distrib, sub_div]

theorem mean_sum {ι : Type*} (s : Finset ι) (B : Finset V) (f : ι → Finset E → ℝ) :
    mean (clusterWeight G S a B) (fun O ↦ ∑ i ∈ s, f i O) =
      ∑ i ∈ s, mean (clusterWeight G S a B) (f i) := by
  simp only [mean, sum_mul]
  rw [sum_comm, sum_div]

theorem mean_const_mul (B : Finset V) (f : Finset E → ℝ) (c : ℝ) :
    mean (clusterWeight G S a B) (fun O ↦ c * f O) = c * mean (clusterWeight G S a B) f := by
  simp only [mean, mul_assoc, ← mul_sum, mul_div_assoc]

/-- Monotone functions need not be nonnegative. -/
theorem mean_le_mean' (ha : ∀ e, 0 < a e) {B B' : Finset V} (h : B ⊆ B') {f : Finset E → ℝ}
    (hf : Monotone f) : mean (clusterWeight G S a B) f ≤ mean (clusterWeight G S a B') f := by
  have h1 := mean_le_mean (G := G) (S := S) ha h (f := fun O ↦ f O + -f ∅)
    (fun O ↦ by linarith [hf (empty_subset O)]) fun O O' hO ↦ add_le_add_left (hf hO) _
  rw [mean_add_const ha, mean_add_const ha] at h1
  linarith

open scoped Classical in
/-- **Wired and free connections.** The vertices `y ∈ Y` are near `x₀`, and `B` is the shell at the
distance `R`. If the probability of a connection from `y` to the distance `n` is at least `θ` with a
wired boundary far from `y`, and at most `p` without, then
`|Y| θ ≤ |Y| p + k (⟨open bonds⟩_B - ⟨open bonds⟩)`, `k` a bound for the number of the `y` near one
bond. -/
theorem card_mul_le {ρ : V → V → ℝ} (ha : ∀ e, 0 < a e) (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hS : ∀ e, ∀ u ∈ S e, ∀ v ∈ S e, ρ u v ≤ 1)
    {x₀ : V} {R r n N k : ℕ} (hR : r + n ≤ R) (hN : R + r ≤ N) (hne : (shell ρ x₀ R).Nonempty)
    {Y : Finset V} (hY : ∀ y ∈ Y, ρ x₀ y ≤ r)
    (hk : ∀ e, #(Y.filter fun y ↦ ∃ v ∈ S e, ρ y v < n) ≤ k) {θ p : ℝ}
    (hθ : ∀ y ∈ Y, θ ≤ mean (clusterWeight G S a (far ρ y N))
      fun O ↦ if Reach S O (far ρ y n) y then 1 else 0)
    (hp : ∀ y ∈ Y, mean (clusterWeight G S a ∅)
      (fun O ↦ if Reach S O (far ρ y n) y then 1 else 0) ≤ p) :
    #Y * θ ≤ #Y * p + k * (mean (clusterWeight G S a (shell ρ x₀ R)) (fun O ↦ (#O : ℝ)) -
      mean (clusterWeight G S a ∅) fun O ↦ (#O : ℝ)) := by
  set B := shell ρ x₀ R with hB
  set f : V → Finset E → ℝ := fun y O ↦ if Reach S O (far ρ y n) y then 1 else 0 with hf
  set J : V → Finset E := fun y ↦ univ.filter fun e ↦ ∃ v ∈ S e, ρ y v < n with hJ
  have hJ1 : ∀ y e, (∃ v ∈ S e, v ∉ far ρ y n) → e ∈ J y := fun y e ⟨v, hv, h⟩ ↦
    mem_filter.2 ⟨mem_univ _, v, hv, by rwa [mem_far, not_le] at h⟩
  -- one vertex
  have h1 : ∀ y ∈ Y, θ ≤ p + (mean (clusterWeight G S a B) (fun O ↦ (#(O ∩ J y) : ℝ)) -
      mean (clusterWeight G S a ∅) fun O ↦ (#(O ∩ J y) : ℝ)) := fun y hy ↦ by
    have hsub : far ρ y N ⊆ far ρ x₀ R := fun v hv ↦ by
      rw [mem_far] at hv ⊢
      have h2 := htri y x₀ v
      rw [hsymm y x₀] at h2
      have h3 : (R : ℝ) + r ≤ N := by exact_mod_cast hN
      linarith [hY y hy]
    have h2 : mean (clusterWeight G S a (far ρ y N)) (f y) ≤
        mean (clusterWeight G S a B) (f y) := by
      refine (mean_le_mean ha hsub (reach_nonneg _ _) (monotone_reach _ _)).trans (le_of_eq ?_)
      symm
      refine mean_eq_of_separates ha (fun v hv ↦ mem_far.2 (mem_shell.1 hv).1) hne ?_ fun O ↦ ?_
      · rintro e ⟨u, hu, hu'⟩ v hv hv'
        rw [mem_far] at hu' hv'
        refine mem_shell.2 ⟨hv', ?_⟩
        linarith [htri x₀ u v, hS e u hu v hv, not_le.1 hu']
      · have h3 : ∀ e, (∃ v ∈ S e, v ∉ far ρ y n) →
            e ∈ univ.filter fun e ↦ ∃ v ∈ S e, v ∉ far ρ x₀ R := by
          rintro e ⟨v, hv, h4⟩
          refine mem_filter.2 ⟨mem_univ _, v, hv, ?_⟩
          rw [mem_far, not_le] at h4 ⊢
          have h5 : (r : ℝ) + n ≤ R := by exact_mod_cast hR
          linarith [htri x₀ y v, hY y hy]
        simp only [hf]
        have h4 := reach_iff_inter (O := O) (x := y) h3
        by_cases h5 : Reach S O (far ρ y n) y
        · rw [ite_eq_left h5, ite_eq_left (h4.1 h5)]
        · rw [ite_eq_right h5, ite_eq_right fun h ↦ h5 (h4.2 h)]
    -- the number of the open bonds near `y`, without the event
    have hmono : Monotone fun O : Finset E ↦ (#(O ∩ J y) : ℝ) - f y O := fun O O' hO ↦ by
      have h3 : O ∩ J y ⊆ O' ∩ J y := inter_subset_inter_right hO
      have h01 : ∀ O, 0 ≤ f y O ∧ f y O ≤ 1 := fun O ↦ by
        simp only [hf]
        split_ifs <;> norm_num
      beta_reduce
      by_cases h4 : O ∩ J y = O' ∩ J y
      · have h5 : f y O = f y O' := by
          simp only [hf]
          have h6 := reach_iff_inter (S := S) (O := O) (x := y) (hJ1 y)
          have h7 := reach_iff_inter (S := S) (O := O') (x := y) (hJ1 y)
          rw [← h4] at h7
          simp only [h6, h7]
        rw [h4, h5]
      · have h5 : #(O ∩ J y) + 1 ≤ #(O' ∩ J y) := card_lt_card (h3.ssubset_of_ne h4)
        have h6 : (#(O ∩ J y) : ℝ) + 1 ≤ #(O' ∩ J y) := by exact_mod_cast h5
        linarith [(h01 O).1, (h01 O').2]
    have h3 := mean_le_mean' (G := G) (S := S) ha (empty_subset B) hmono
    rw [mean_sub, mean_sub] at h3
    linarith [hθ y hy, hp y hy]
  -- the sum over the vertices
  have h2 := sum_le_sum h1
  rw [sum_const, sum_add_distrib, sum_const, nsmul_eq_mul, nsmul_eq_mul, sum_sub_distrib,
    ← mean_sum, ← mean_sum] at h2
  refine h2.trans (add_le_add_right ?_ _)
  have h3 : ∀ O : Finset E, ∑ y ∈ Y, (#(O ∩ J y) : ℝ) =
      ∑ e ∈ O, (#(Y.filter fun y ↦ ∃ v ∈ S e, ρ y v < n) : ℝ) := fun O ↦ by
    have h4 : ∀ y, (#(O ∩ J y) : ℝ) = ∑ e ∈ O, if ∃ v ∈ S e, ρ y v < n then 1 else 0 := fun y ↦ by
      rw [sum_boole]
      congr 2
      ext e
      simp [hJ]
    rw [sum_congr rfl fun y _ ↦ h4 y, sum_comm]
    exact sum_congr rfl fun e _ ↦ sum_boole _ _
  have h4 := mean_le_mean' (G := G) (S := S) ha (empty_subset B)
    (f := fun O ↦ (k : ℝ) * #O - ∑ y ∈ Y, (#(O ∩ J y) : ℝ)) fun O O' hO ↦ by
      have h5 : ∀ O : Finset E, (k : ℝ) * #O - ∑ y ∈ Y, (#(O ∩ J y) : ℝ) =
          ∑ e ∈ O, ((k : ℝ) - #(Y.filter fun y ↦ ∃ v ∈ S e, ρ y v < n)) := fun O ↦ by
        rw [h3, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]
      beta_reduce
      rw [h5, h5]
      exact sum_le_sum_of_subset_of_nonneg hO fun e _ _ ↦ sub_nonneg.2 (Nat.cast_le.2 (hk e))
  rw [mean_sub, mean_sub, mean_const_mul, mean_const_mul] at h4
  linarith

end LGT.HomogeneousClusters

end

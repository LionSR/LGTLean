/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sums over connected families of finite sets

Let `J γ` be a finite set of sites for every `γ` in a finite family `s` of *polymers*, and let
`v γ ≥ 0`. A set `C` of polymers is *connected* if it is not the union of two nonempty parts whose
sites are disjoint. If

`Σ_{γ ∈ s, e ∈ J γ} v γ exp(β |J γ|) ≤ β` for every site `e`,

then the sum of `Π_{γ ∈ C} v γ` over the connected sets `C ⊆ s` with a polymer at `e` is at most
`exp β - 1` (`ManyBody.sum_connected_prod_le`). This is a criterion of the kind used for the
convergence of cluster expansions. Different polymers may have the same sites.

*Proof.* A set `F` of polymers is *rooted* at a set `R` of sites if every nonempty part of `F` meets
`R` or a site of the rest of `F`. The sum over the rooted sets is at most `exp(β |R|)`
(`ManyBody.sum_rooted_prod_le`), by induction on `s`: the polymers of `F` that meet `R` are any set
`B` of such polymers, and the others are rooted at the sites of `B`.

This file mentions no gauge theory and no operators; it belongs in QICLean.

## Main definitions

* `ManyBody.IsRootedFamily J R F`, `ManyBody.IsConnectedFamily J C`.
-/

open Finset

namespace ManyBody

variable {Γ E : Type*} [DecidableEq Γ] [DecidableEq E] {J : Γ → Finset E} {R : Finset E}
  {s F C : Finset Γ} {v : Γ → ℝ} {β : ℝ}

/-- A set `F` of polymers is **rooted** at the set `R` of sites: every nonempty `U ⊆ F` has a
polymer that meets `R` or a polymer of `F \ U`. -/
def IsRootedFamily (J : Γ → Finset E) (R : Finset E) (F : Finset Γ) : Prop :=
  ∀ U ⊆ F, U.Nonempty → ∃ γ ∈ U, ¬ Disjoint (J γ) (R ∪ (F \ U).biUnion J)

/-- A set `C` of polymers is **connected**: it is not empty, and every nonempty `U ⊂ C` has a
polymer that meets a polymer of `C \ U`. -/
def IsConnectedFamily (J : Γ → Finset E) (C : Finset Γ) : Prop :=
  C.Nonempty ∧ ∀ U ⊆ C, U.Nonempty → U ≠ C → ∃ γ ∈ U, ¬ Disjoint (J γ) ((C \ U).biUnion J)

/-- A connected set is rooted at every site of its polymers. -/
theorem IsConnectedFamily.isRootedFamily (h : IsConnectedFamily J C) {e : E}
    (he : e ∈ C.biUnion J) : IsRootedFamily J {e} C := fun U hU hne ↦ by
  by_cases hUC : U = C
  · obtain ⟨γ, hγ, heγ⟩ := mem_biUnion.1 he
    exact ⟨γ, hUC ▸ hγ, not_disjoint_iff.2 ⟨e, heγ, mem_union_left _ (mem_singleton_self e)⟩⟩
  · obtain ⟨γ, hγ, h1⟩ := h.2 U hU hne hUC
    exact ⟨γ, hγ, fun h2 ↦ h1 (h2.mono_right subset_union_right)⟩

/-- One polymer is connected. -/
theorem isConnectedFamily_singleton (J : Γ → Finset E) (γ : Γ) : IsConnectedFamily J {γ} :=
  ⟨singleton_nonempty γ, fun _ hU hne hU' ↦
    absurd ((subset_singleton_iff.1 hU).resolve_left hne.ne_empty) hU'⟩

/-- The union of two connected sets that have a site in common is connected. -/
theorem IsConnectedFamily.union {C' : Finset Γ} (h : IsConnectedFamily J C)
    (h' : IsConnectedFamily J C') (hCC : ¬ Disjoint (C.biUnion J) (C'.biUnion J)) :
    IsConnectedFamily J (C ∪ C') := by
  refine ⟨h.1.mono subset_union_left, fun U hU hne hUC ↦ ?_⟩
  -- A part of `C` that is not empty and not everything meets the rest of `C`.
  have key : ∀ {D : Finset Γ}, IsConnectedFamily J D → D ⊆ C ∪ C' → (U ∩ D).Nonempty →
      U ∩ D ≠ D → ∃ γ ∈ U, ¬ Disjoint (J γ) (((C ∪ C') \ U).biUnion J) := by
    intro D hD hDC h1 h2
    obtain ⟨γ, hγ, h3⟩ := hD.2 _ inter_subset_right h1 h2
    refine ⟨γ, (mem_inter.1 hγ).1, fun h4 ↦ h3 (h4.mono_right
      (biUnion_subset_biUnion_of_subset_left J fun x hx ↦ ?_))⟩
    obtain ⟨h5, h6⟩ := mem_sdiff.1 hx
    exact mem_sdiff.2 ⟨hDC h5, fun h7 ↦ h6 (mem_inter.2 ⟨h7, h5⟩)⟩
  obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 hCC
  obtain ⟨γ, hγ, h1⟩ := mem_biUnion.1 he
  obtain ⟨δ, hδ, h2⟩ := mem_biUnion.1 he'
  by_cases h3 : (U ∩ C).Nonempty ∧ U ∩ C ≠ C
  · exact key h subset_union_left h3.1 h3.2
  by_cases h4 : (U ∩ C').Nonempty ∧ U ∩ C' ≠ C'
  · exact key h' subset_union_right h4.1 h4.2
  -- `U` contains or avoids each of the two sets.
  have h5 : C ⊆ U ∨ Disjoint U C := by
    by_cases h6 : (U ∩ C).Nonempty
    · exact Or.inl (inter_eq_right.1 (not_not.1 fun h7 ↦ h3 ⟨h6, h7⟩))
    · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h6))
  have h6 : C' ⊆ U ∨ Disjoint U C' := by
    by_cases h6 : (U ∩ C').Nonempty
    · exact Or.inl (inter_eq_right.1 (not_not.1 fun h7 ↦ h4 ⟨h6, h7⟩))
    · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h6))
  obtain h5 | h5 := h5 <;> obtain h6 | h6 := h6
  · exact absurd (hU.antisymm (union_subset h5 h6)) hUC
  · exact ⟨γ, h5 hγ, not_disjoint_iff.2 ⟨e, h1, mem_biUnion.2
      ⟨δ, mem_sdiff.2 ⟨mem_union_right _ hδ, disjoint_right.1 h6 hδ⟩, h2⟩⟩⟩
  · exact ⟨δ, h6 hδ, not_disjoint_iff.2 ⟨e, h2, mem_biUnion.2
      ⟨γ, mem_sdiff.2 ⟨mem_union_left _ hγ, disjoint_right.1 h5 hγ⟩, h1⟩⟩⟩
  · exact absurd (disjoint_self_iff_empty U |>.1
      ((disjoint_union_right.2 ⟨h5, h6⟩).mono_right hU)) hne.ne_empty

/-- The polymers of a rooted set that do not meet the root are rooted at the sites of the others. -/
theorem IsRootedFamily.filter_disjoint (h : IsRootedFamily J R F) :
    IsRootedFamily J ((F.filter fun γ ↦ ¬ Disjoint (J γ) R).biUnion J)
      (F.filter fun γ ↦ Disjoint (J γ) R) := fun U hU hne ↦ by
  obtain ⟨γ, hγ, h1⟩ := h U (hU.trans (filter_subset _ _)) hne
  obtain ⟨e, he, h2⟩ := not_disjoint_iff.1 h1
  refine ⟨γ, hγ, not_disjoint_iff.2 ⟨e, he, ?_⟩⟩
  have hR : Disjoint (J γ) R := (mem_filter.1 (hU hγ)).2
  obtain h3 | h3 := mem_union.1 h2
  · exact absurd h3 (disjoint_left.1 hR he)
  obtain ⟨δ, hδ, h4⟩ := mem_biUnion.1 h3
  obtain ⟨hδF, hδU⟩ := mem_sdiff.1 hδ
  by_cases h5 : Disjoint (J δ) R
  · exact mem_union_right _ (mem_biUnion.2 ⟨δ, mem_sdiff.2 ⟨mem_filter.2 ⟨hδF, h5⟩, hδU⟩, h4⟩)
  · exact mem_union_left _ (mem_biUnion.2 ⟨δ, mem_filter.2 ⟨hδF, h5⟩, h4⟩)

open Classical in
/-- **The sum over the sets rooted at `R`** is at most `exp(β |R|)`. -/
theorem sum_rooted_prod_le (hv : ∀ γ ∈ s, 0 ≤ v γ)
    (h : ∀ e, ∑ γ ∈ s with e ∈ J γ, v γ * Real.exp (β * (J γ).card) ≤ β) (R : Finset E) :
    ∑ F ∈ s.powerset with IsRootedFamily J R F, ∏ γ ∈ F, v γ ≤ Real.exp (β * R.card) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s R with
  | _ n ih =>
  set t := s.filter fun γ ↦ ¬ Disjoint (J γ) R with ht
  set t' := s.filter fun γ ↦ Disjoint (J γ) R with ht'
  obtain ht0 | ht0 := t.eq_empty_or_nonempty
  · -- No polymer meets the root: only the empty set is rooted.
    have h1 : (s.powerset.filter (IsRootedFamily J R)) ⊆ {∅} := fun F hF ↦ by
      obtain ⟨hFs, hF⟩ := mem_filter.1 hF
      rw [mem_powerset] at hFs
      by_contra hne
      obtain ⟨γ, hγ, h2⟩ := hF F subset_rfl (ne_empty_iff_nonempty.1 (by simpa using hne))
      have h3 : γ ∈ t := mem_filter.2 ⟨hFs hγ, by simpa using h2⟩
      simp [ht0] at h3
    have h2 : 0 ≤ β * R.card := by
      obtain rfl | ⟨e, -⟩ := R.eq_empty_or_nonempty
      · simp
      · exact mul_nonneg ((sum_nonneg fun γ hγ ↦ mul_nonneg (hv γ (mem_filter.1 hγ).1)
          (Real.exp_nonneg _)).trans (h e)) (Nat.cast_nonneg _)
    calc _ ≤ ∑ F ∈ ({∅} : Finset (Finset Γ)), ∏ γ ∈ F, v γ :=
          sum_le_sum_of_subset_of_nonneg h1 fun F hF _ ↦ by simp [mem_singleton.1 hF]
      _ = 1 := by simp
      _ ≤ _ := Real.one_le_exp h2
  have hts : t ⊆ s := filter_subset _ _
  have hts' : t' ⊆ s := filter_subset _ _
  have hcard : t'.card < n := by
    have h1 := card_filter_add_card_filter_not (s := s) fun γ ↦ Disjoint (J γ) R
    have h2 := ht0.card_pos
    rw [← ht, ← ht', hn] at h1
    omega
  have hih : ∀ B ∈ t.powerset, ∑ F ∈ t'.powerset with IsRootedFamily J (B.biUnion J) F,
      ∏ γ ∈ F, v γ ≤ ∏ γ ∈ B, Real.exp (β * (J γ).card) := fun B hB ↦ by
    have hβ : 0 ≤ β := by
      obtain ⟨γ, hγ⟩ := ht0
      obtain ⟨e, -, -⟩ := not_disjoint_iff.1 (mem_filter.1 hγ).2
      exact (sum_nonneg fun γ hγ ↦ mul_nonneg (hv γ (mem_filter.1 hγ).1)
          (Real.exp_nonneg _)).trans (h e)
    refine (ih _ hcard (fun γ hγ ↦ hv γ (hts' hγ)) (fun e ↦ (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ hts') fun γ hγ _ ↦ mul_nonneg (hv γ (mem_filter.1 hγ).1)
        (Real.exp_nonneg _)).trans (h e)) (B.biUnion J) rfl).trans ?_
    rw [← Real.exp_sum, ← mul_sum]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hβ)
    exact_mod_cast card_biUnion_le
  calc ∑ F ∈ s.powerset with IsRootedFamily J R F, ∏ γ ∈ F, v γ
      ≤ ∑ p ∈ t.powerset.sigma fun B ↦
          t'.powerset.filter (IsRootedFamily J (B.biUnion J)),
          (∏ γ ∈ p.1, v γ) * ∏ γ ∈ p.2, v γ := by
        have hsplit : ∀ F : Finset Γ, (F.filter fun γ ↦ ¬ Disjoint (J γ) R) ∪
            F.filter (fun γ ↦ Disjoint (J γ) R) = F := fun F ↦ by
          rw [union_comm, filter_union_filter_not_eq]
        have hinj : Set.InjOn (fun F : Finset Γ ↦ (⟨F.filter fun γ ↦ ¬ Disjoint (J γ) R,
            F.filter fun γ ↦ Disjoint (J γ) R⟩ : Σ _ : Finset Γ, Finset Γ))
            (s.powerset.filter (IsRootedFamily J R)) := fun F _ F' _ hF ↦ by
          simp only [Sigma.mk.injEq, heq_eq_eq] at hF
          rw [← hsplit F, ← hsplit F', hF.1, hF.2]
        have hprod : ∀ F : Finset Γ, ∏ γ ∈ F, v γ = (∏ γ ∈ F with ¬ Disjoint (J γ) R, v γ) *
            ∏ γ ∈ F with Disjoint (J γ) R, v γ := fun F ↦ by
          rw [mul_comm, prod_filter_mul_prod_filter_not]
        rw [sum_congr rfl fun F _ ↦ hprod F, ← sum_image (g := fun F : Finset Γ ↦
          (⟨F.filter fun γ ↦ ¬ Disjoint (J γ) R, F.filter fun γ ↦ Disjoint (J γ) R⟩ :
            Σ _ : Finset Γ, Finset Γ))
          (f := fun p ↦ (∏ γ ∈ p.1, v γ) * ∏ γ ∈ p.2, v γ) hinj]
        refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p hp _ ↦ ?_
        · obtain ⟨F, hF, rfl⟩ := mem_image.1 hp
          obtain ⟨hFs, hF⟩ := mem_filter.1 hF
          rw [mem_powerset] at hFs
          exact mem_sigma.2 ⟨mem_powerset.2 (filter_subset_filter _ hFs),
            mem_filter.2 ⟨mem_powerset.2 (filter_subset_filter _ hFs), hF.filter_disjoint⟩⟩
        · obtain ⟨h1, h2⟩ := mem_sigma.1 hp
          exact mul_nonneg (prod_nonneg fun γ hγ ↦ hv γ (hts (mem_powerset.1 h1 hγ)))
            (prod_nonneg fun γ hγ ↦ hv γ (hts' (mem_powerset.1 (mem_filter.1 h2).1 hγ)))
    _ = ∑ B ∈ t.powerset, (∏ γ ∈ B, v γ) *
          ∑ F ∈ t'.powerset with IsRootedFamily J (B.biUnion J) F, ∏ γ ∈ F, v γ := by
        rw [sum_sigma]
        simp_rw [mul_sum]
    _ ≤ ∑ B ∈ t.powerset, ∏ γ ∈ B, v γ * Real.exp (β * (J γ).card) := by
        refine sum_le_sum fun B hB ↦ ?_
        rw [prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (hih B hB)
          (prod_nonneg fun γ hγ ↦ hv γ (hts (mem_powerset.1 hB hγ)))
    _ = ∏ γ ∈ t, (1 + v γ * Real.exp (β * (J γ).card)) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ γ ∈ t, v γ * Real.exp (β * (J γ).card)) := by
        rw [Real.exp_sum]
        refine prod_le_prod₀ (fun γ hγ ↦ ?_) fun γ _ ↦ ?_
        · have := mul_nonneg (hv γ (hts hγ)) (Real.exp_nonneg (β * (J γ).card))
          linarith
        · rw [add_comm]
          exact Real.add_one_le_exp _
    _ ≤ Real.exp (β * R.card) := by
        refine Real.exp_le_exp.2 ?_
        calc _ ≤ ∑ γ ∈ t, ∑ e ∈ R, if e ∈ J γ then v γ * Real.exp (β * (J γ).card) else 0 := by
              refine sum_le_sum fun γ hγ ↦ ?_
              obtain ⟨hγs, h1⟩ := mem_filter.1 hγ
              obtain ⟨e, h2, h3⟩ := not_disjoint_iff.1 h1
              have h4 := mul_nonneg (hv γ hγs) (Real.exp_nonneg (β * (J γ).card))
              refine le_trans (by rw [ite_eq_left h2]) (single_le_sum (f := fun e ↦
                if e ∈ J γ then v γ * Real.exp (β * (J γ).card) else 0) (fun e _ ↦ ?_) h3)
              split_ifs <;> [exact h4; exact le_rfl]
          _ ≤ ∑ γ ∈ s, ∑ e ∈ R, if e ∈ J γ then v γ * Real.exp (β * (J γ).card) else 0 :=
              sum_le_sum_of_subset_of_nonneg hts fun γ hγ _ ↦ sum_nonneg fun e _ ↦ by
                split_ifs <;> [exact mul_nonneg (hv γ hγ) (Real.exp_nonneg _); exact le_rfl]
          _ = ∑ e ∈ R, ∑ γ ∈ s with e ∈ J γ, v γ * Real.exp (β * (J γ).card) := by
              rw [sum_comm]
              exact sum_congr rfl fun e _ ↦ (sum_filter _ _).symm
          _ ≤ ∑ _e ∈ R, β := sum_le_sum fun e _ ↦ h e
          _ = β * R.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

open Classical in
/-- **The sum over the connected sets with a polymer at a given site** is at most `exp β - 1`. -/
theorem sum_connected_prod_le (hv : ∀ γ ∈ s, 0 ≤ v γ)
    (h : ∀ e, ∑ γ ∈ s with e ∈ J γ, v γ * Real.exp (β * (J γ).card) ≤ β) (e : E) :
    ∑ C ∈ s.powerset with IsConnectedFamily J C ∧ e ∈ C.biUnion J, ∏ γ ∈ C, v γ ≤
      Real.exp β - 1 := by
  have h1 := sum_rooted_prod_le hv h {e}
  rw [card_singleton, Nat.cast_one, mul_one] at h1
  have h2 : (∅ : Finset Γ) ∈ s.powerset.filter (IsRootedFamily J {e}) :=
    mem_filter.2 ⟨empty_mem_powerset s, fun U hU hne ↦
      absurd (subset_empty.1 hU) hne.ne_empty⟩
  rw [← add_sum_erase _ _ h2, prod_empty] at h1
  refine le_sub_iff_add_le'.2 (le_trans ?_ h1)
  gcongr
  · intro C hC _
    exact prod_nonneg fun γ hγ ↦ hv γ (mem_powerset.1 (mem_filter.1 (mem_erase.1 hC).2).1 hγ)
  · intro C hC
    obtain ⟨hCs, hC1, hC2⟩ := mem_filter.1 hC
    exact mem_erase.2 ⟨hC1.1.ne_empty, mem_filter.2 ⟨hCs, hC1.isRootedFamily hC2⟩⟩

end ManyBody

namespace LGT.PEPS

/-- The element `e` is the one of `J` that carries the weight. -/
def rootLink {E : Type*} (J : Finset E) (e : E) : Prop := ∃ h : J.Nonempty, h.choose = e

end LGT.PEPS

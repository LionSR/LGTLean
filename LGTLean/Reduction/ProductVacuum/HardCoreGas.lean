/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The partition function of a gas of disjoint sets

Let `w J` be numbers, the activities, on the finite subsets `J` of a set of sites. The partition
function of a finite set `S` of sites is

`Z(S) = Σ ∏_i w(J_i)`,

the sum over the sets `{J_1, …, J_r}` of nonempty and pairwise disjoint subsets of `S`
(`LGT.ProductVacuum.gasPartition`). If `|w J| ≤ u J` and, for every site `e`,

`Σ_{J ∋ e} u(J) e^{a (|J| - 1)} ≤ 1 - e^{-a}`,

then

* `Z(S) ≠ 0`, and `|Z(S \ T)| ≤ e^{a |T|} |Z(S)|` for `T ⊆ S`
  (`LGT.ProductVacuum.IsSmallActivity.gasPartition_ne_zero`,
  `LGT.ProductVacuum.IsSmallActivity.norm_gasPartition_sdiff_le`);
* two families of activities with the same bound `u` have partition functions with
  `|Z_w(S)| ≤ |Z_{w'}(S)| exp(Σ_J |w J - w' J| e^{a |J|})`
  (`LGT.ProductVacuum.IsSmallActivity.norm_gasPartition_le_mul_exp`).

The second statement bounds the ratio of two partition functions by the activities in which they
differ, without a dependence on the number of sites.

*Proof.* The first statement is an induction on the number of sites with
`Z(S) = Z(S \ {e}) + Σ_{J ∋ e} w(J) Z(S \ J)`. For the second one changes the activities one at a
time: `Z` is affine in `w J`, with the coefficient `Z(S \ J)`. No series is expanded and no
logarithm is taken.

This file mentions no gauge theory and no quantum mechanics; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT

namespace ProductVacuum

variable {α : Type*} [DecidableEq α]

/-- The sets of nonempty and pairwise disjoint subsets of `S`. -/
def disjointFamilies (S : Finset α) : Finset (Finset (Finset α)) :=
  S.powerset.powerset.filter fun F ↦ ∅ ∉ F ∧ ∀ J ∈ F, ∀ J' ∈ F, J ≠ J' → Disjoint J J'

theorem mem_disjointFamilies {S : Finset α} {F : Finset (Finset α)} :
    F ∈ disjointFamilies S ↔
      (∀ J ∈ F, J ⊆ S) ∧ ∅ ∉ F ∧ ∀ J ∈ F, ∀ J' ∈ F, J ≠ J' → Disjoint J J' := by
  simp only [disjointFamilies, mem_filter, mem_powerset, subset_iff (s₁ := F)]

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **The partition function** of the gas of disjoint nonempty subsets of `S` with the activities
`w`. -/
def gasPartition (w : Finset α → 𝕜) (S : Finset α) : 𝕜 :=
  ∑ F ∈ disjointFamilies S, ∏ J ∈ F, w J

@[simp]
theorem gasPartition_empty (w : Finset α → 𝕜) : gasPartition w ∅ = 1 := by
  have h : disjointFamilies (∅ : Finset α) = {∅} := by
    ext F
    rw [mem_disjointFamilies, mem_singleton]
    refine ⟨fun h ↦ eq_empty_of_forall_notMem fun J hJ ↦ h.2.1 ?_, by rintro rfl; simp⟩
    rwa [← subset_empty.1 (h.1 J hJ)]
  rw [gasPartition, h, sum_singleton, prod_empty]

/-- The families that contain a given set `J`. -/
theorem sum_disjointFamilies_filter_mem (w : Finset α → 𝕜) {S J : Finset α} (hJ : J.Nonempty)
    (hJS : J ⊆ S) :
    ∑ F ∈ (disjointFamilies S).filter (J ∈ ·), ∏ K ∈ F, w K = w J * gasPartition w (S \ J) := by
  rw [gasPartition, mul_sum]
  have hnot : ∀ F ∈ disjointFamilies (S \ J), J ∉ F := fun F hF h ↦ by
    obtain ⟨x, hx⟩ := hJ
    exact (mem_sdiff.1 ((mem_disjointFamilies.1 hF).1 J h hx)).2 hx
  refine sum_bij' (fun F _ ↦ F.erase J) (fun F _ ↦ insert J F) (fun F hF ↦ ?_) (fun F hF ↦ ?_)
    (fun F hF ↦ insert_erase (mem_filter.1 hF).2) (fun F hF ↦ erase_insert (hnot F hF))
    fun F hF ↦ (mul_prod_erase F w (mem_filter.1 hF).2).symm
  · obtain ⟨h1, h2⟩ := mem_filter.1 hF
    obtain ⟨h3, h4, h5⟩ := mem_disjointFamilies.1 h1
    refine mem_disjointFamilies.2 ⟨fun K hK ↦ ?_, fun h ↦ h4 (mem_of_mem_erase h),
      fun K hK K' hK' ↦ h5 K (mem_of_mem_erase hK) K' (mem_of_mem_erase hK')⟩
    exact subset_sdiff.2 ⟨h3 K (mem_of_mem_erase hK),
      h5 K (mem_of_mem_erase hK) J h2 (ne_of_mem_erase hK)⟩
  · obtain ⟨h3, h4, h5⟩ := mem_disjointFamilies.1 hF
    refine mem_filter.2 ⟨mem_disjointFamilies.2 ⟨fun K hK ↦ ?_, fun h ↦ ?_,
      fun K hK K' hK' hne ↦ ?_⟩, mem_insert_self _ _⟩
    · rcases mem_insert.1 hK with rfl | hK
      · exact hJS
      · exact (h3 K hK).trans sdiff_subset
    · rcases mem_insert.1 h with h | h
      · exact hJ.ne_empty h.symm
      · exact h4 h
    · rcases mem_insert.1 hK with h1 | h1 <;> rcases mem_insert.1 hK' with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact h1 ▸ (subset_sdiff.1 (h3 K' h2)).2.symm
      · exact h2 ▸ (subset_sdiff.1 (h3 K h1)).2
      · exact h5 K h1 K' h2 hne

/-- **The recursion**: a site `e` is in no set, or in exactly one. -/
theorem gasPartition_eq_erase_add (w : Finset α → 𝕜) (S : Finset α) (e : α) :
    gasPartition w S = gasPartition w (S.erase e) +
      ∑ J ∈ S.powerset.filter (e ∈ ·), w J * gasPartition w (S \ J) := by
  have h1 : (disjointFamilies S).filter (fun F ↦ ∀ J ∈ F, e ∉ J) =
      disjointFamilies (S.erase e) := by
    ext F
    simp only [mem_filter, mem_disjointFamilies, subset_erase]
    exact ⟨fun h ↦ ⟨fun J hJ ↦ ⟨h.1.1 J hJ, h.2 J hJ⟩, h.1.2⟩,
      fun h ↦ ⟨⟨fun J hJ ↦ (h.1 J hJ).1, h.2⟩, fun J hJ ↦ (h.1 J hJ).2⟩⟩
  have h2 : (disjointFamilies S).filter (fun F ↦ ¬ ∀ J ∈ F, e ∉ J) =
      (S.powerset.filter (e ∈ ·)).biUnion fun J ↦ (disjointFamilies S).filter (J ∈ ·) := by
    ext F
    simp only [mem_filter, mem_biUnion, mem_powerset, not_forall, not_not, exists_prop]
    exact ⟨fun ⟨h, J, hJ, heJ⟩ ↦ ⟨J, ⟨(mem_disjointFamilies.1 h).1 J hJ, heJ⟩, h, hJ⟩,
      fun ⟨J, ⟨_, heJ⟩, h, hJ⟩ ↦ ⟨h, J, hJ, heJ⟩⟩
  rw [gasPartition, ← sum_filter_add_sum_filter_not _ fun F ↦ ∀ J ∈ F, e ∉ J, h1, h2, sum_biUnion]
  · refine congrArg (_ + ·) (sum_congr rfl fun J hJ ↦ ?_)
    obtain ⟨h3, h4⟩ := mem_filter.1 hJ
    exact sum_disjointFamilies_filter_mem w ⟨e, h4⟩ (mem_powerset.1 h3)
  · intro J hJ J' hJ' hne
    refine disjoint_left.2 fun F hF hF' ↦ ?_
    obtain ⟨h3, h4⟩ := mem_filter.1 hF
    exact disjoint_left.1 ((mem_disjointFamilies.1 h3).2.2 J h4 J' (mem_filter.1 hF').2 hne)
      (mem_filter.1 hJ).2 (mem_filter.1 hJ').2

/-- **The partition function is affine in every activity.** -/
theorem gasPartition_update (w : Finset α → 𝕜) {S J : Finset α} (hJ : J.Nonempty) (hJS : J ⊆ S)
    (z : 𝕜) : gasPartition (Function.update w J z) S =
      gasPartition w S + (z - w J) * gasPartition w (S \ J) := by
  have hcongr : ∀ {F : Finset (Finset α)}, J ∉ F →
      ∏ K ∈ F, Function.update w J z K = ∏ K ∈ F, w K := fun hF ↦
    prod_congr rfl fun K hK ↦ Function.update_of_ne (ne_of_mem_of_not_mem hK hF) _ _
  have h1 : gasPartition (Function.update w J z) (S \ J) = gasPartition w (S \ J) := by
    refine sum_congr rfl fun F hF ↦ hcongr fun h ↦ ?_
    obtain ⟨x, hx⟩ := hJ
    exact (mem_sdiff.1 ((mem_disjointFamilies.1 hF).1 J h hx)).2 hx
  have h2 (w' : Finset α → 𝕜) : gasPartition w' S = w' J * gasPartition w' (S \ J) +
      ∑ F ∈ (disjointFamilies S).filter (J ∉ ·), ∏ K ∈ F, w' K := by
    rw [← sum_disjointFamilies_filter_mem w' hJ hJS, gasPartition,
      sum_filter_add_sum_filter_not]
  rw [h2, h2 w, h1, Function.update_self, sum_congr rfl fun F hF ↦ hcongr (mem_filter.1 hF).2]
  ring

/-- **Small activities**: the numbers `u J ≥ 0` for the subsets `J` of the finite set `S` satisfy
`Σ_{J ∋ e} u(J) e^{a (|J| - 1)} ≤ 1 - e^{-a}` for every site `e`. -/
structure IsSmallActivity (u : Finset α → ℝ) (a : ℝ) (S : Finset α) : Prop where
  nonneg : ∀ J, 0 ≤ u J
  sum_le : ∀ e ∈ S, ∑ J ∈ S.powerset.filter (e ∈ ·), u J * Real.exp (a * (J.card - 1)) ≤
    1 - Real.exp (-a)

namespace IsSmallActivity

variable {u : Finset α → ℝ} {a : ℝ} {S T : Finset α} {w w' : Finset α → 𝕜}

theorem mono (h : IsSmallActivity u a S) (hT : T ⊆ S) : IsSmallActivity u a T where
  nonneg := h.nonneg
  sum_le e he := (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (powerset_mono.2 hT))
    fun J _ _ ↦ mul_nonneg (h.nonneg J) (Real.exp_pos _).le).trans (h.sum_le e (hT he))

private theorem sdiff_le_of_erase_le (h : ∀ S' ⊆ S, ∀ e ∈ S',
    ‖gasPartition w (S'.erase e)‖ ≤ Real.exp a * ‖gasPartition w S'‖) (hT : T ⊆ S) :
    ‖gasPartition w (S \ T)‖ ≤ Real.exp (a * T.card) * ‖gasPartition w S‖ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert e T he ih =>
    obtain ⟨heS, hTS⟩ := insert_subset_iff.1 hT
    have h1 := h (S \ T) sdiff_subset e (mem_sdiff.2 ⟨heS, he⟩)
    rw [sdiff_insert, card_insert_of_notMem he]
    refine h1.trans ((mul_le_mul_of_nonneg_left (ih hTS) (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf

private theorem ne_zero_and_erase_le (h : IsSmallActivity u a S) (hw : ∀ J, ‖w J‖ ≤ u J) :
    gasPartition w S ≠ 0 ∧
      ∀ e ∈ S, ‖gasPartition w (S.erase e)‖ ≤ Real.exp a * ‖gasPartition w S‖ := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have key : ∀ e ∈ S, gasPartition w (S.erase e) ≠ 0 ∧
        ‖gasPartition w (S.erase e)‖ ≤ Real.exp a * ‖gasPartition w S‖ := fun e he ↦ by
      have hlt := erase_ssubset he
      refine ⟨(ih _ hlt (h.mono hlt.subset)).1, ?_⟩
      set z := ‖gasPartition w (S.erase e)‖
      have h1 : ∀ J ∈ S.powerset.filter (e ∈ ·), ‖w J * gasPartition w (S \ J)‖ ≤
          u J * Real.exp (a * (J.card - 1)) * z := fun J hJ ↦ by
        obtain ⟨hJS, heJ⟩ := mem_filter.1 hJ
        have h2 : S \ J = S.erase e \ J.erase e := by
          ext x
          simp only [mem_sdiff, mem_erase]
          by_cases hx : x = e
          · simp [hx, heJ]
          · simp [hx]
        have h3 := sdiff_le_of_erase_le (w := w) (a := a) (S := S.erase e) (T := J.erase e)
          (fun S' hS' ↦ (ih S' (hS'.trans_ssubset hlt) (h.mono (hS'.trans hlt.subset))).2)
          (erase_subset_erase e (mem_powerset.1 hJS))
        rw [← h2, card_erase_of_mem heJ, Nat.cast_pred (card_pos.2 ⟨e, heJ⟩)] at h3
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (hw J) h3 (norm_nonneg _) (h.nonneg J)
      have h4 : ‖∑ J ∈ S.powerset.filter (e ∈ ·), w J * gasPartition w (S \ J)‖ ≤
          (1 - Real.exp (-a)) * z := by
        refine (norm_sum_le_of_le _ h1).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h.sum_le e he) (norm_nonneg _)
      have h5 : z ≤ ‖gasPartition w S‖ + (1 - Real.exp (-a)) * z := by
        have h6 : gasPartition w (S.erase e) = gasPartition w S -
            ∑ J ∈ S.powerset.filter (e ∈ ·), w J * gasPartition w (S \ J) := by
          rw [gasPartition_eq_erase_add w S e, add_sub_cancel_right]
        calc z = _ := congrArg norm h6
          _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)
      have h7 : Real.exp (-a) * z ≤ ‖gasPartition w S‖ := by linarith
      calc z = Real.exp a * (Real.exp (-a) * z) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ _ := by gcongr
    refine ⟨?_, fun e he ↦ (key e he).2⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    · intro h0
      obtain ⟨h1, h2⟩ := key e he
      rw [h0, norm_zero, mul_zero] at h2
      exact h1 (norm_le_zero_iff.1 h2)

/-- **The partition function does not vanish.** -/
theorem gasPartition_ne_zero (h : IsSmallActivity u a S) (hw : ∀ J, ‖w J‖ ≤ u J) :
    gasPartition w S ≠ 0 :=
  (h.ne_zero_and_erase_le hw).1

/-- **Removing sites**: `|Z(S \ T)| ≤ e^{a |T|} |Z(S)|`. -/
theorem norm_gasPartition_sdiff_le (h : IsSmallActivity u a S) (hw : ∀ J, ‖w J‖ ≤ u J)
    (hT : T ⊆ S) : ‖gasPartition w (S \ T)‖ ≤ Real.exp (a * T.card) * ‖gasPartition w S‖ :=
  sdiff_le_of_erase_le (fun _ hS' ↦ ((h.mono hS').ne_zero_and_erase_le hw).2) hT

/-- Changing the activities on a family `𝒥` of nonempty sets. -/
private theorem norm_piecewise_le (h : IsSmallActivity u a S) (hw : ∀ J, ‖w J‖ ≤ u J)
    (hw' : ∀ J, ‖w' J‖ ≤ u J) (𝒥 : Finset (Finset α)) (h𝒥 : ∀ J ∈ 𝒥, J.Nonempty ∧ J ⊆ S) :
    ‖gasPartition (𝒥.piecewise w w') S‖ ≤ ‖gasPartition w' S‖ *
      Real.exp (∑ J ∈ 𝒥, ‖w J - w' J‖ * Real.exp (a * J.card)) := by
  induction 𝒥 using Finset.induction_on with
  | empty => simp
  | insert J 𝒥 hJ ih =>
    obtain ⟨hne, hJS⟩ := h𝒥 J (mem_insert_self _ _)
    have h1 : ∀ K, ‖𝒥.piecewise w w' K‖ ≤ u K := fun K ↦ by
      by_cases hK : K ∈ 𝒥
      · rw [piecewise_eq_of_mem _ _ _ hK]
        exact hw K
      · rw [piecewise_eq_of_notMem _ _ _ hK]
        exact hw' K
    have h2 := h.norm_gasPartition_sdiff_le h1 hJS
    rw [piecewise_insert, gasPartition_update _ hne hJS, piecewise_eq_of_notMem _ _ _ hJ,
      sum_insert hJ, Real.exp_add]
    set Z := ‖gasPartition (𝒥.piecewise w w') S‖
    set x := ‖w J - w' J‖ * Real.exp (a * J.card)
    calc _ ≤ Z + ‖w J - w' J‖ * (Real.exp (a * J.card) * Z) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          gcongr
      _ = (x + 1) * Z := by ring
      _ ≤ Real.exp x * (‖gasPartition w' S‖ * _) :=
          mul_le_mul (Real.add_one_le_exp x) (ih fun K hK ↦ h𝒥 K (mem_insert_of_mem hK))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring

/-- **Two partition functions**: for activities `w`, `w'` with the same bound `u`,
`|Z_w(S)| ≤ |Z_{w'}(S)| exp(Σ_J |w J - w' J| e^{a |J|})`. Only the sets with `w J ≠ w' J`
contribute. -/
theorem norm_gasPartition_le_mul_exp (h : IsSmallActivity u a S) (hw : ∀ J, ‖w J‖ ≤ u J)
    (hw' : ∀ J, ‖w' J‖ ≤ u J) :
    ‖gasPartition w S‖ ≤ ‖gasPartition w' S‖ *
      Real.exp (∑ J ∈ S.powerset.erase ∅, ‖w J - w' J‖ * Real.exp (a * J.card)) := by
  have h1 := h.norm_piecewise_le hw hw' (S.powerset.erase ∅) fun J hJ ↦
    ⟨ne_empty_iff_nonempty.1 (ne_of_mem_erase hJ), mem_powerset.1 (mem_of_mem_erase hJ)⟩
  have h2 : gasPartition ((S.powerset.erase ∅).piecewise w w') S = gasPartition w S := by
    refine sum_congr rfl fun F hF ↦ prod_congr rfl fun J hJ ↦ piecewise_eq_of_mem _ _ _ ?_
    obtain ⟨h3, h4, -⟩ := mem_disjointFamilies.1 hF
    exact mem_erase.2 ⟨fun h ↦ h4 (h ▸ hJ), mem_powerset.2 (h3 J hJ)⟩
  rwa [h2] at h1

/-- **A lower bound** of a partition function by another one. -/
theorem exp_neg_mul_norm_gasPartition_le (h : IsSmallActivity u a S) (hw : ∀ J, ‖w J‖ ≤ u J)
    (hw' : ∀ J, ‖w' J‖ ≤ u J) :
    Real.exp (-∑ J ∈ S.powerset.erase ∅, ‖w J - w' J‖ * Real.exp (a * J.card)) *
      ‖gasPartition w' S‖ ≤ ‖gasPartition w S‖ := by
  have h1 := h.norm_gasPartition_le_mul_exp hw' hw
  simp only [norm_sub_rev (w' _)] at h1
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

end IsSmallActivity

end ProductVacuum

end LGT

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PlaquetteInfluence

/-!
# The closed plaquettes in a sub-box, for all outsides

The random clusters of `LGTLean/Net/GroupShell.lean` in a sub-box with a given outside, where all
elements outside are open.

* `LGT.CubicCells.abs_mean_plaqs_sub_le`: **a function of the closed plaquettes in the interior has
  the same mean as for the Potts clusters on the cubes with a free boundary, up to the bound
  `LGT.CubicCells.columnBound`** for an open link in space or an open column in the interior.
* `LGT.CubicCells.mean_hasOpenColumn_le`: the probability of such links has the same bound, for all
  outsides.
* `LGT.CubicCells.mean_all_le_pow`: **events in disjoint sets of elements**, each with probability
  at most `v` for every outside of its set, hold together with probability at most `v ^ k`.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.FactorClusters

open SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E] {f : ClusterFactor E} {p : E → ℝ}

open scoped Classical in
/-- **Events in disjoint sets.** See the module docstring. -/
theorem mean_all_le_pow (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {ι : Type*} {v : ℝ} (hv0 : 0 ≤ v)
    {K : ι → Finset E} {P : ι → Finset E → Prop} (hP : ∀ i O, P i O ↔ P i (O ∩ K i)) (Y : Finset ι)
    (hd : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → Disjoint (K i) (K j))
    (hv : ∀ i ∈ Y, ∀ η, mean f (outerValues (K i) p η) (fun O ↦ if P i O then 1 else 0) ≤ v) :
    mean f p (fun O ↦ if ∀ i ∈ Y, P i O then 1 else 0) ≤ v ^ Y.card := by
  induction Y using Finset.induction_on with
  | empty => simp [mean_const hp hp1]
  | insert y Y hy ih =>
    have h1 := ih (fun i hi j hj ↦ hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      fun i hi ↦ hv i (mem_insert_of_mem hi)
    have hQ : ∀ O O' : Finset E, O \ K y = O' \ K y → ((∀ i ∈ Y, P i O) ↔ ∀ i ∈ Y, P i O') :=
      fun O O' h ↦ forall₂_congr fun i hi ↦ by
        have h2 := hd y (mem_insert_self _ _) i (mem_insert_of_mem hi) fun g ↦ hy (g ▸ hi)
        have h3 : ∀ O : Finset E, O ∩ K i = (O \ K y) ∩ K i := fun O ↦ by
          ext e
          simp only [mem_inter, mem_sdiff]
          exact ⟨fun g ↦ ⟨⟨g.1, fun g' ↦ disjoint_left.1 h2 g' g.2⟩, g.2⟩, fun g ↦ ⟨g.1.1, g.2⟩⟩
        rw [hP i O, hP i O', h3 O, h3 O', h]
    rw [card_insert_of_notMem hy, pow_succ, mean_eq_outer (K y) hp hp1]
    have h2 : ∀ O, mean f (outerValues (K y) p (O \ K y))
        (fun O ↦ if ∀ i ∈ insert y Y, P i O then 1 else 0) ≤
          v * if ∀ i ∈ Y, P i O then 1 else 0 := fun O ↦ by
      by_cases h : ∀ i ∈ Y, P i O
      · rw [ite_eq_left h, mul_one]
        refine (mean_mono (outerValues_nonneg _ hp _) (outerValues_le_one _ hp1 _) fun O' ↦ ?_).trans
          (hv y (mem_insert_self _ _) (O \ K y))
        by_cases h3 : ∀ i ∈ insert y Y, P i O'
        · rw [ite_eq_left h3, ite_eq_left (h3 y (mem_insert_self _ _))]
        · rw [ite_eq_right h3]; split_ifs <;> norm_num
      · rw [ite_eq_right h, mul_zero]
        refine le_of_eq ((mean_outerValues_eq_of_agree (G := fun _ ↦ 0) fun A hA ↦ ?_).trans
          (mean_const (outerValues_nonneg _ hp _) (outerValues_le_one _ hp1 _) 0))
        refine ite_eq_right fun h3 ↦ h ?_
        refine (hQ _ _ ?_).1 fun i hi ↦ h3 i (mem_insert_of_mem hi)
        rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hA, empty_union,
          Finset.sdiff_idem, Finset.sdiff_idem]
    refine (mean_mono hp hp1 h2).trans ?_
    rw [mean_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hv0

end LGT.FactorClusters

namespace LGT.CubicCells

open GroupClusters FactorClusters
open SpinClusters (bernoulli outerValues outerValues_nonneg outerValues_le_one)

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B] [Finite B] {lo hi : Fin 3 → ℕ} {τ : Fin 3}
  {p : BoxPlaq n ⊕ BoxLink n → ℝ}

theorem sum_hasOpenColumn_le (hτ : lo τ < hi τ) (hn : ∀ j, hi j ≤ n j) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) (η : Finset (BoxPlaq n ⊕ BoxLink n))
    [DecidablePred (HasOpenColumn (n := n) τ lo hi)] :
    ∑ O, bernoulli (outerValues (innerCells n lo hi) p η) O *
      (if HasOpenColumn τ lo hi O then 1 else 0) ≤ columnBound τ lo hi p := by
  classical
  refine le_trans (le_of_eq (sum_congr rfl fun O _ ↦ by congr)) ((hasOpenColumn_le hτ (hn τ)
    (outerValues_nonneg _ hp η) (outerValues_le_one _ hp1 η)).trans (le_of_eq ?_))
  exact columnBound_congr fun l hl' ↦ ite_eq_left (mem_innerCells_inr.2 hl')

open scoped Classical in
theorem mean_hasOpenColumn_le (hτ : lo τ < hi τ) (hn : ∀ j, hi j ≤ n j) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) (η : Finset (BoxPlaq n ⊕ BoxLink n)) :
    mean (groupFactor n B) (outerValues (innerCells n lo hi) p η)
      (fun O ↦ if HasOpenColumn τ lo hi O then 1 else 0) ≤ columnBound τ lo hi p := by
  refine le_trans (mean_le_sum_bernoulli (outerValues_nonneg _ hp η) (outerValues_le_one _ hp1 η)
    (fun O ↦ by split_ifs <;> norm_num) fun O O' hO ↦ ?_) (sum_hasOpenColumn_le hτ hn hp hp1 η)
  by_cases h2 : HasOpenColumn τ lo hi O
  · rw [ite_eq_left h2, ite_eq_left (h2.mono hO)]
  · rw [ite_eq_right h2]; split_ifs <;> norm_num

theorem closedPart_congr {O O' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (h : O ∩ plaqCells n = O' ∩ plaqCells n) : closedPart O = closedPart O' := by
  classical
  ext i
  have h1 := Finset.ext_iff.1 h (.inl i)
  simp only [mem_inter, plaqCells, mem_map, mem_univ, true_and, Function.Embedding.inl_apply,
    Sum.inl.injEq, exists_eq, and_true] at h1
  simp only [closedPart, mem_filter, mem_univ, true_and, h1]

/-- **The open links in the interior have a small influence on the plaquettes.** -/
theorem abs_mean_plaqs_gauge_le (hhi : hi τ ≤ n τ) (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    {D : Finset (BoxLink n)} (hD : ∀ l ∈ D, ¬InnerLink lo hi l ∧ p (.inr l) = 1)
    (hD' : ∀ l, ¬InnerLink lo hi l → l ∉ D → p (.inr l) = 0)
    {H : Finset (BoxPlaq n) → ℝ} (hH0 : ∀ ω, 0 ≤ H ω) (hH1 : ∀ ω, H ω ≤ 1)
    [DecidablePred (HasOpenColumn (n := n) τ lo hi)] :
    |mean (groupFactor n B) p (fun O ↦ H (closedPart O)) -
        mean (groupFactor n B) (outerValues (plaqCells n) p (D.map .inr))
          (fun O ↦ H (closedPart O))| ≤
      ∑ O, bernoulli p O * if HasOpenColumn τ lo hi O then 1 else 0 := by
  classical
  have hq := outerValues_nonneg (plaqCells n) hp (D.map .inr)
  have hq1 := outerValues_le_one (plaqCells n) hp1 (D.map .inr)
  refine le_trans (abs_mean_sub_le_of_good hp hp1 (plaqCells n) (fun O ↦ hH0 _) (fun O ↦ hH1 _)
    ((mean_const (f := groupFactor n B) hq hq1 0).ge.trans (mean_mono hq hq1 fun O ↦ hH0 _))
    ((mean_mono hq hq1 fun O ↦ hH1 _).trans (mean_const (f := groupFactor n B) hq hq1 1).le)
    (bad := HasOpenColumn τ lo hi) (fun O O' h hO ↦ HasOpenColumn.mono h hO) fun O hO hbad ↦ ?_)
      (le_of_eq (sum_congr rfl fun O _ ↦ by congr))
  rw [sdiff_plaqCells_eq hD hD' hO]
  refine (mean_plaqs_gauge (isGaugeFree_columns τ hhi (lo := lo) (fun l hl ↦ ?_)
    (fun l hl ↦ ?_) fun x ↦ ?_) p (fun O O' h ↦ by rw [closedPart_congr h])).symm
  · exact (hD l (by simpa using hl)).1
  · have h1 := mem_innerPart.1 hl
    refine ⟨h1.2, ?_⟩
    by_contra h2
    exact hbad (.inl ⟨l, h1.1, h1.2, h2⟩)
  · by_contra h1
    push Not at h1
    exact hbad (.inr ⟨x, fun k hk h2 h3 ↦ mem_innerPart.1 (h1 k hk h2 h3)⟩)

/-- Open links outside have no influence, if the plaquettes outside are open. -/
theorem mean_plaqs_outer_links (hn : ∀ j, hi j ≤ n j) (p : BoxPlaq n ⊕ BoxLink n → ℝ)
    {H : Finset (BoxPlaq n) → ℝ} (hH : ∀ ω, H ω = H (ω ∩ interiorPlaqs n lo hi)) :
    mean (groupFactor n B) (outerValues ((interiorPlaqs n lo hi).map .inl) p
        (cells (interiorPlaqs n lo hi)ᶜ (outerLinks n lo hi))) (fun O ↦ H (closedPart O)) =
      mean (groupFactor n B) (outerValues ((interiorPlaqs n lo hi).map .inl) p
        (cells (interiorPlaqs n lo hi)ᶜ ∅)) fun O ↦ H (closedPart O) := by
  classical
  obtain ⟨c, hc, h⟩ := groupFactor_outer_links (B := B) (lo := lo) hn
  set I := interiorPlaqs n lo hi with hI
  have hs : ∀ D, cells I ᶜ D \ I.map .inl = cells Iᶜ D := fun D ↦ by
    refine sdiff_eq_self_of_disjoint (disjoint_left.2 fun x hx hx' ↦ ?_)
    obtain ⟨i, hi', rfl⟩ := mem_map.1 hx'
    simp [cells, hi'] at hx
  refine mean_outerValues_congr _ (fun O O' hO ↦ ?_) hc fun A hA ↦ by rw [hs, hs]; exact h A hA
  rw [hH (closedPart O), hH (closedPart O')]
  congr 1
  ext i
  have h1 := Finset.ext_iff.1 hO (.inl i)
  simp only [mem_inter, mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
    exists_eq_right] at h1
  simp only [closedPart, mem_inter, mem_filter, mem_univ, true_and]
  tauto

/-- **A function of the closed plaquettes in the interior.** See the module docstring. -/
theorem abs_mean_plaqs_sub_le (hτ : lo τ < hi τ) (hn : ∀ j, hi j ≤ n j) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) {H : Finset (BoxPlaq n) → ℝ} (hH0 : ∀ ω, 0 ≤ H ω) (hH1 : ∀ ω, H ω ≤ 1)
    (hH : ∀ ω, H ω = H (ω ∩ interiorPlaqs n lo hi)) :
    |mean (groupFactor n B) (outerValues (innerCells n lo hi) p univ) (fun O ↦ H (closedPart O)) -
      mean (cubeFactor n B ∅) (outerValues (interiorPlaqs n lo hi)
        (fun i ↦ dualProb (Nat.card B) (p (.inl i))) ∅) H| ≤ columnBound τ lo hi p := by
  classical
  have hB : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  have h1 := abs_mean_plaqs_gauge_le (B := B) (τ := τ) (lo := lo) (hi := hi) (hn τ)
    (outerValues_nonneg (innerCells n lo hi) hp univ)
    (outerValues_le_one (innerCells n lo hi) hp1 univ) (D := outerLinks n lo hi)
    (fun l hl ↦ ⟨mem_outerLinks.1 hl, by
      rw [outerValues, ite_eq_right (mt mem_innerCells_inr.1 (mem_outerLinks.1 hl)),
        ite_eq_left (mem_univ _)]⟩) (fun l hl h ↦ (h (mem_outerLinks.2 hl)).elim) hH0 hH1
  have e1 : outerValues (plaqCells n) (outerValues (innerCells n lo hi) p univ)
      ((outerLinks n lo hi).map .inr) = outerValues ((interiorPlaqs n lo hi).map .inl) p
        (cells (interiorPlaqs n lo hi)ᶜ (outerLinks n lo hi)) := funext fun x ↦ by
    rcases x with i | l
    · by_cases h : InnerPlaq lo hi i <;>
        simp [outerValues, plaqCells, mem_innerCells_inl, mem_interiorPlaqs, cells, h]
    · by_cases h : InnerLink lo hi l <;>
        simp [outerValues, plaqCells, mem_outerLinks, cells, h]
  have e2 : outerValues ((interiorPlaqs n lo hi).map .inl) p (cells (interiorPlaqs n lo hi)ᶜ ∅) =
      Sum.elim (outerValues (interiorPlaqs n lo hi) (fun i ↦ p (.inl i)) univ) fun _ ↦ 0 :=
    funext fun x ↦ by
      rcases x with i | l
      · by_cases h : i ∈ interiorPlaqs n lo hi <;> simp [outerValues, cells, h]
      · simp [outerValues, cells]
  have e3 : (fun e ↦ dualProb (Nat.card B) (outerValues (interiorPlaqs n lo hi)
      (fun i ↦ p (.inl i)) univ e)) = outerValues (interiorPlaqs n lo hi)
        (fun i ↦ dualProb (Nat.card B) (p (.inl i))) ∅ := funext fun i ↦ by
    by_cases h : i ∈ interiorPlaqs n lo hi
    · simp [outerValues, h]
    · simp [outerValues, h, dualProb_one]
  rw [e1, mean_plaqs_outer_links hn p hH, e2, mean_closedPart_eq
    (outerValues_nonneg _ (fun i ↦ hp _) _) (outerValues_le_one _ (fun i ↦ hp1 _) _), e3] at h1
  exact h1.trans (sum_hasOpenColumn_le hτ hn hp hp1 univ)

end LGT.CubicCells

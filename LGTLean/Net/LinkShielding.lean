/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ElementInfluence
import LGTLean.Net.GaugeShift

/-!
# The open links in the interior have a small influence

The random clusters of the plaquettes and links of a box for a finite abelian group `B`. The links
that are not in the interior of a sub-box have the probabilities zero or one; let `D` be those with
the probability one. An element `e` that is not a link in `D` is given, and `ratio f e O` is the
quotient of the numbers of solutions with and without `e` (`LGTLean/Net/ElementInfluence.lean`).

* `LGT.CubicCells.HasOpenColumn`: an open link in the interior has another direction than `τ`, or
  all links of a column in the direction `τ` are open from one face to the opposite face.
* `LGT.CubicCells.mean_ratio_gauge`: if this is not so, the conditional mean of the quotient for a
  plaquette, given the open links, is exactly the one without open links in the interior.
* `LGT.CubicCells.abs_mean_ratio_sub_le`: **so the mean of the quotient for a plaquette differs from
  the one without open links in the interior by at most the probability of
  `LGT.CubicCells.HasOpenColumn` for independent elements.** This holds for free links outside
  (`D` empty) and for fixed ones.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT

namespace FactorClusters

open SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E] {f : ClusterFactor E} {p : E → ℝ}

/-- Only the sets with the given elements outside `K` matter. -/
theorem mean_outerValues_eq_of_agree {K η : Finset E} {F G : Finset E → ℝ}
    (h : ∀ A ⊆ K, F (A ∪ η \ K) = G (A ∪ η \ K)) :
    mean f (outerValues K p η) F = mean f (outerValues K p η) G := by
  rw [mean, mean, sum_outerValues, sum_outerValues]
  congr 1
  exact sum_congr rfl fun A hA ↦ by rw [h A (mem_powerset.1 hA)]

open scoped Classical in
/-- **A mean of conditional means that are nearly always the same.** -/
theorem abs_mean_sub_le_of_good (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (K : Finset E)
    {F : Finset E → ℝ} (hF0 : ∀ O, 0 ≤ F O) (hF1 : ∀ O, F O ≤ 1) {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    {bad : Finset E → Prop} (hbad : ∀ O O', O ⊆ O' → bad O → bad O')
    (h : ∀ O, weight f p O ≠ 0 → ¬bad O → mean f (outerValues K p (O \ K)) F = M) :
    |mean f p F - M| ≤ ∑ O, bernoulli p O * if bad O then 1 else 0 := by
  have h1 : mean f p (fun O ↦ if bad O then 1 else 0) ≤
      ∑ O, bernoulli p O * if bad O then 1 else 0 :=
    mean_le_sum_bernoulli hp hp1 (fun O ↦ by split_ifs <;> norm_num) fun O O' hO ↦ by
      by_cases h2 : bad O
      · rw [ite_eq_left h2, ite_eq_left (hbad O O' hO h2)]
      · rw [ite_eq_right h2]; split_ifs <;> norm_num
  refine le_trans ?_ h1
  have hZ := sum_weight_pos_of_mem (f := f) hp hp1
  have h2 : mean f p F - M =
      (∑ O, (mean f (outerValues K p (O \ K)) F - M) * weight f p O) / ∑ O, weight f p O := by
    simp only [sub_mul, sum_sub_distrib]
    rw [← sum_mul_weight_eq_outer K hp hp1, ← mul_sum, sub_div, mul_div_cancel_right₀ _ hZ.ne',
      mean]
  rw [h2, abs_div, abs_of_pos hZ, mean]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun O _ ↦ ?_)) hZ.le
  rw [abs_mul, abs_of_nonneg (weight_nonneg hp hp1 O)]
  by_cases h3 : weight f p O = 0
  · rw [h3, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg hp hp1 O)
    have hq := outerValues_nonneg K hp (O \ K)
    have hq1 := outerValues_le_one K hp1 (O \ K)
    split_ifs with h4
    · have h5 := (mean_const (f := f) hq hq1 0).symm.le.trans (mean_mono hq hq1 hF0)
      have h6 := (mean_mono hq hq1 hF1).trans (mean_const (f := f) hq hq1 1).le
      rw [abs_le]
      constructor <;> linarith
    · rw [h O h3 h4, sub_self, abs_zero]

end FactorClusters

namespace CubicCells

open GroupClusters FactorClusters
open SpinClusters (bernoulli outerValues outerValues_nonneg outerValues_le_one)

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B] [Finite B]

/-- **The quotient for a plaquette does not see links that a gauge transformation removes.** -/
theorem ratio_gauge {O : Finset (BoxPlaq n ⊕ BoxLink n)} {F : Finset (BoxLink n)}
    (h : IsGaugeFree B O F) (e : BoxPlaq n) :
    ratio (groupFactor n B) (.inl e) (O ∪ F.map .inr) = ratio (groupFactor n B) (.inl e) O := by
  have h1 : IsGaugeFree B (insert (.inl e) O) F := h.congr fun l hl ↦ by
    rcases mem_insert.1 hl with hl | hl
    · cases hl
    · exact hl
  have hB : (Nat.card B : ℝ) ^ #F ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  rw [ratio, ratio, groupFactor_gauge h1, groupFactor_gauge h, mul_div_mul_left _ _ hB,
    insert_union]

/-- The links among the elements. -/
theorem map_inr_sdiff (D : Finset (BoxLink n)) :
    (D.map .inr : Finset (BoxPlaq n ⊕ BoxLink n)) \ plaqCells n = D.map .inr := by
  refine sdiff_eq_self_of_disjoint (disjoint_left.2 fun e h1 h2 ↦ ?_)
  obtain ⟨l, -, rfl⟩ := mem_map.1 h1
  simp [plaqCells] at h2

omit [Finite B] in
theorem isGaugeFree_union {D F : Finset (BoxLink n)} (h : IsGaugeFree B (D.map .inr) F)
    {A : Finset (BoxPlaq n ⊕ BoxLink n)} (hA : A ⊆ plaqCells n) :
    IsGaugeFree B (A ∪ D.map .inr) F := h.congr fun l hl ↦ by
  rcases mem_union.1 hl with hl | hl
  · have h1 := hA hl
    simp [plaqCells] at h1
  · exact hl

/-- **The conditional mean of the quotient, given the open links.** -/
theorem mean_ratio_gauge {D F : Finset (BoxLink n)} (h : IsGaugeFree B (D.map .inr) F)
    (p : BoxPlaq n ⊕ BoxLink n → ℝ) (e : BoxPlaq n) :
    mean (groupFactor n B) (outerValues (plaqCells n) p ((D ∪ F).map .inr))
        (ratio (groupFactor n B) (.inl e)) =
      mean (groupFactor n B) (outerValues (plaqCells n) p (D.map .inr))
        (ratio (groupFactor n B) (.inl e)) := by
  let H : Finset (BoxPlaq n ⊕ BoxLink n) → ℝ := fun O ↦
    ratio (groupFactor n B) (.inl e) (O ∩ plaqCells n ∪ D.map .inr)
  have hH : ∀ A ⊆ plaqCells n, ∀ D' : Finset (BoxLink n),
      H (A ∪ D'.map .inr) = ratio (groupFactor n B) (.inl e) (A ∪ D.map .inr) := fun A hA D' ↦ by
    have h1 : (A ∪ D'.map .inr) ∩ plaqCells n = A := by
      rw [union_inter_distrib_right, inter_eq_left.2 hA]
      refine union_eq_left.2 fun x hx ↦ ?_
      obtain ⟨h2, h3⟩ := mem_inter.1 hx
      obtain ⟨l, -, rfl⟩ := mem_map.1 h2
      simp [plaqCells] at h3
    simp only [H, h1]
  have h1 := mean_plaqs_gauge h p (H := H) fun O O' hO ↦ by simp only [H, hO]
  rw [mean_outerValues_eq_of_agree (F := H) (G := ratio (groupFactor n B) (.inl e)) fun A hA ↦ by
      rw [map_inr_sdiff, hH A hA],
    mean_outerValues_eq_of_agree (F := H) (G := ratio (groupFactor n B) (.inl e)) fun A hA ↦ by
      rw [map_inr_sdiff, hH A hA, map_union, ← union_assoc,
        ratio_gauge (isGaugeFree_union h hA)]] at h1
  exact h1.symm

/-! ### The bad sets of links -/

/-- An open link in the interior of a sub-box with another direction than `τ`, or an open column. -/
def HasOpenColumn (τ : Fin 3) (lo hi : Fin 3 → ℕ) (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Prop :=
  (∃ l : BoxLink n, .inr l ∈ O ∧ InnerLink lo hi l ∧ l.val.2 ≠ τ) ∨
    ∃ x : BoxVertex n, ∀ k, ∀ h : k < n τ, lo τ ≤ k → k < hi τ →
      .inr (columnLink τ x k h) ∈ O ∧ InnerLink lo hi (columnLink τ x k h)

theorem HasOpenColumn.mono {τ : Fin 3} {lo hi : Fin 3 → ℕ} {O O' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (h : O ⊆ O') (hO : HasOpenColumn τ lo hi O) : HasOpenColumn τ lo hi O' := by
  unfold HasOpenColumn at hO ⊢
  refine hO.imp (fun ⟨l, h1, h2⟩ ↦ ⟨l, h h1, h2⟩) fun ⟨x, h1⟩ ↦ ⟨x, fun k hk h2 h3 ↦ ?_⟩
  obtain ⟨h4, h5⟩ := h1 k hk h2 h3
  exact ⟨h h4, h5⟩

open scoped Classical in
/-- The links in the interior among a set of elements. -/
def innerPart (lo hi : Fin 3 → ℕ) (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Finset (BoxLink n) :=
  univ.filter fun l ↦ .inr l ∈ O ∧ InnerLink lo hi l

theorem mem_innerPart {lo hi : Fin 3 → ℕ} {O : Finset (BoxPlaq n ⊕ BoxLink n)} {l : BoxLink n} :
    l ∈ innerPart lo hi O ↔ .inr l ∈ O ∧ InnerLink lo hi l := by simp [innerPart]

/-- The open links are those of `D` and some in the interior. -/
theorem sdiff_plaqCells_eq {f : ClusterFactor (BoxPlaq n ⊕ BoxLink n)} {lo hi : Fin 3 → ℕ}
    {p : BoxPlaq n ⊕ BoxLink n → ℝ} {D : Finset (BoxLink n)}
    (hD : ∀ l ∈ D, ¬InnerLink lo hi l ∧ p (.inr l) = 1)
    (hD' : ∀ l, ¬InnerLink lo hi l → l ∉ D → p (.inr l) = 0)
    {O : Finset (BoxPlaq n ⊕ BoxLink n)} (hO : weight f p O ≠ 0) :
    O \ plaqCells n = (D ∪ innerPart lo hi O).map .inr := by
  have hb : ∀ e, (if e ∈ O then p e else 1 - p e) ≠ 0 := fun e h ↦ by
    refine hO ?_
    rw [weight, bernoulli, prod_eq_zero (mem_univ e) h, zero_mul]
  ext (q | l)
  · simp [plaqCells]
  · have h1 : (.inr l : BoxPlaq n ⊕ BoxLink n) ∈ O \ plaqCells n ↔ .inr l ∈ O := by
      simp [plaqCells]
    have h2 : (.inr l : BoxPlaq n ⊕ BoxLink n) ∈ (D ∪ innerPart lo hi O).map .inr ↔
        l ∈ D ∨ l ∈ innerPart lo hi O := by simp
    rw [h1, h2]
    have h3 := hb (.inr l)
    constructor
    · intro h
      by_cases hl : InnerLink lo hi l
      · exact .inr (mem_innerPart.2 ⟨h, hl⟩)
      · by_contra h4
        rw [ite_eq_left h, hD' l hl fun h5 ↦ h4 (.inl h5)] at h3
        exact h3 rfl
    · rintro (h | h)
      · by_contra h4
        rw [ite_eq_right h4, (hD l h).2, sub_self] at h3
        exact h3 rfl
      · exact (mem_innerPart.1 h).1

open scoped Classical in
/-- **The open links in the interior have a small influence on a plaquette.** See the module
docstring. -/
theorem abs_mean_ratio_sub_le {τ : Fin 3} {lo hi : Fin 3 → ℕ} (hhi : hi τ ≤ n τ)
    {p : BoxPlaq n ⊕ BoxLink n → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    {D : Finset (BoxLink n)} (hD : ∀ l ∈ D, ¬InnerLink lo hi l ∧ p (.inr l) = 1)
    (hD' : ∀ l, ¬InnerLink lo hi l → l ∉ D → p (.inr l) = 0) (e : BoxPlaq n) :
    |mean (groupFactor n B) p (ratio (groupFactor n B) (.inl e)) -
        mean (groupFactor n B) (outerValues (plaqCells n) p (D.map .inr))
          (ratio (groupFactor n B) (.inl e))| ≤
      ∑ O, bernoulli p O * if HasOpenColumn τ lo hi O then 1 else 0 := by
  have hq := outerValues_nonneg (plaqCells n) hp (D.map .inr)
  have hq1 := outerValues_le_one (plaqCells n) hp1 (D.map .inr)
  set M := mean (groupFactor n B) (outerValues (plaqCells n) p (D.map .inr))
    (ratio (groupFactor n B) (.inl e)) with hM
  have hM0 : 0 ≤ M := (mean_const (f := groupFactor n B) hq hq1 0).symm.le.trans
    (mean_mono hq hq1 (ratio_nonneg _))
  have hM1 : M ≤ 1 := (mean_mono hq hq1 (ratio_le_one _)).trans
    (mean_const (f := groupFactor n B) hq hq1 1).le
  refine abs_mean_sub_le_of_good hp hp1 (plaqCells n) (ratio_nonneg _) (ratio_le_one _) hM0 hM1
    (bad := HasOpenColumn τ lo hi) (fun O O' h hO ↦ HasOpenColumn.mono h hO) fun O hO hbad ↦ ?_
  rw [sdiff_plaqCells_eq hD hD' hO]
  refine mean_ratio_gauge (isGaugeFree_columns τ hhi (lo := lo) (fun l hl ↦ ?_) (fun l hl ↦ ?_)
    fun x ↦ ?_) p e
  · refine (hD l ?_).1
    simpa using hl
  · have h1 := mem_innerPart.1 hl
    refine ⟨h1.2, ?_⟩
    by_contra h2
    exact hbad (.inl ⟨l, h1.1, h1.2, h2⟩)
  · by_contra h1
    push Not at h1
    exact hbad (.inr ⟨x, fun k hk h2 h3 ↦ mem_innerPart.1 (h1 k hk h2 h3)⟩)

end CubicCells

end LGT

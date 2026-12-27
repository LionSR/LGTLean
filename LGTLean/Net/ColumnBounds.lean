/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkShielding

/-!
# The influence of the outside on a link, and the probability of open columns

The random clusters of the plaquettes and links of a box for a finite abelian group `B`, and a
sub-box with the corners `lo` and `hi`.

* `LGT.SpinClusters.sum_bernoulli_subset`: independent elements of a set `S` are all open with the
  probability `Π_{e ∈ S} p_e`.
* `LGT.CubicCells.hasOpenColumn_le`: **the probability of `LGT.CubicCells.HasOpenColumn` for
  independent elements** is at most the sum of `p` over the links in the interior that do not have
  the direction `τ`, plus the sum over the columns of the product of `p` over the column.
* `LGT.CubicCells.HasOpenHalf`: an open link in the interior that does not have the direction `τ`,
  or an open part of a column from a given vertex to one of the two faces.
* `LGT.CubicCells.abs_mean_ratio_link_sub_le`: **the mean of the quotient for a closed link differs
  from `1 / |B|` by at most the probability of this event for independent elements, whatever the
  probabilities of all other elements are**, in the box and outside.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT

namespace SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Independent elements that are all open.** -/
theorem sum_bernoulli_subset (p : E → ℝ) (S : Finset E) :
    ∑ O, bernoulli p O * (if S ⊆ O then 1 else 0) = ∏ e ∈ S, p e := by
  -- close the elements of `S` with the probability zero in place of `1 - p`
  have h1 := (prod_add p (fun e ↦ if e ∈ S then 0 else 1 - p e) univ).symm
  rw [powerset_univ] at h1
  have h2 : ∏ e, (p e + if e ∈ S then 0 else 1 - p e) = ∏ e ∈ S, p e := by
    rw [← prod_subset (subset_univ S) fun e _ he ↦ by rw [ite_eq_right he]; ring]
    exact prod_congr rfl fun e he ↦ by rw [ite_eq_left he, add_zero]
  rw [← h2, ← h1]
  refine sum_congr rfl fun O _ ↦ ?_
  by_cases h : S ⊆ O
  · rw [ite_eq_left h, mul_one, bernoulli_eq]
    congr 1
    exact prod_congr rfl fun e he ↦ (ite_eq_right fun g ↦ (mem_sdiff.1 he).2 (h g)).symm
  · obtain ⟨e, he, heO⟩ := not_subset.1 h
    have h3 : ∏ i ∈ univ \ O, (if i ∈ S then 0 else 1 - p i) = 0 :=
      prod_eq_zero (mem_sdiff.2 ⟨mem_univ e, heO⟩) (ite_eq_left he)
    rw [ite_eq_right h, mul_zero, h3, mul_zero]

/-- The union bound. -/
theorem sum_bernoulli_exists_le {ι : Type*} {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (J : Finset ι) (S : ι → Finset E) {bad : Finset E → Prop} [DecidablePred bad]
    (h : ∀ O, bad O → ∃ j ∈ J, S j ⊆ O) :
    ∑ O, bernoulli p O * (if bad O then 1 else 0) ≤ ∑ j ∈ J, ∏ e ∈ S j, p e := by
  simp only [← sum_bernoulli_subset]
  rw [sum_comm]
  refine sum_le_sum fun O _ ↦ ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (bernoulli_nonneg hp hp1 O)
  have h0 : ∀ j ∈ J, (0 : ℝ) ≤ if S j ⊆ O then 1 else 0 := fun j _ ↦ by split_ifs <;> norm_num
  split_ifs with hO
  · obtain ⟨j, hj, h1⟩ := h O hO
    refine le_trans ?_ (single_le_sum h0 hj)
    rw [ite_eq_left h1]
  · exact sum_nonneg h0

end SpinClusters

namespace CubicCells

open GroupClusters FactorClusters
open SpinClusters (bernoulli outerValues sum_bernoulli_exists_le)

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B] [Finite B]

/-- The heights from `a` to `b` in a column with `N` links. -/
def heights (N a b : ℕ) : Finset (Fin N) := univ.filter fun k ↦ a ≤ (k : ℕ) ∧ (k : ℕ) < b

/-- The links of the column of `x` in the direction `τ` from the height `a` to the height `b`. -/
def columnPart (τ : Fin 3) (x : BoxVertex n) (a b : ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  (heights (n τ) a b).image fun k : Fin (n τ) ↦ .inr (columnLink τ x k k.isLt)

theorem columnPart_subset {τ : Fin 3} {x : BoxVertex n} {a b : ℕ}
    {O : Finset (BoxPlaq n ⊕ BoxLink n)} : columnPart τ x a b ⊆ O ↔
      ∀ k, ∀ h : k < n τ, a ≤ k → k < b → .inr (columnLink τ x k h) ∈ O := by
  constructor
  · intro h k hk h1 h2
    exact h (mem_image.2 ⟨⟨k, hk⟩, mem_filter.2 ⟨mem_univ _, h1, h2⟩, rfl⟩)
  · intro h e he
    obtain ⟨k, hk, rfl⟩ := mem_image.1 he
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hk
    exact h k k.isLt h1 h2

/-- The product over a part of a column. -/
theorem prod_columnPart (τ : Fin 3) (x : BoxVertex n) (a b : ℕ) (p : BoxPlaq n ⊕ BoxLink n → ℝ) :
    ∏ e ∈ columnPart τ x a b, p e =
      ∏ k ∈ heights (n τ) a b, p (.inr (columnLink τ x k k.isLt)) := by
  refine prod_image fun k _ k' _ h ↦ Fin.ext ?_
  have h1 := congrArg (fun l : BoxLink n ↦ (l.val.1 τ : ℕ)) (Sum.inr_injective h)
  simpa [columnLink] using h1

open scoped Classical in
/-- The links in the interior of a sub-box that do not have the direction `τ`. -/
def innerSpaceLinks (τ : Fin 3) (lo hi : Fin 3 → ℕ) : Finset (BoxLink n) :=
  univ.filter fun l ↦ InnerLink lo hi l ∧ l.val.2 ≠ τ

open scoped Classical in
/-- One vertex for every column in the interior of a sub-box, at the height `lo τ`. -/
def innerColumns (τ : Fin 3) (lo hi : Fin 3 → ℕ) : Finset (BoxVertex n) :=
  univ.filter fun x ↦ (x τ : ℕ) = lo τ ∧ ∀ j, j ≠ τ → lo j < (x j : ℕ) ∧ (x j : ℕ) < hi j

open scoped Classical in
/-- **The probability of an open link in space or of an open column.** -/
theorem hasOpenColumn_le {τ : Fin 3} {lo hi : Fin 3 → ℕ} (hlo : lo τ < hi τ) (hhi : hi τ ≤ n τ)
    {p : BoxPlaq n ⊕ BoxLink n → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    ∑ O, bernoulli p O * (if HasOpenColumn τ lo hi O then 1 else 0) ≤
      ∑ l ∈ innerSpaceLinks τ lo hi, p (.inr l) +
        ∑ x ∈ innerColumns τ lo hi, ∏ e ∈ columnPart τ x (lo τ) (hi τ), p e := by
  refine (sum_bernoulli_exists_le hp hp1
    ((innerSpaceLinks τ lo hi).disjSum (innerColumns τ lo hi))
    (Sum.elim (fun l ↦ {.inr l}) fun x ↦ columnPart τ x (lo τ) (hi τ)) fun O hO ↦ ?_).trans
      (le_of_eq ?_)
  · rcases hO with ⟨l, h1, h2⟩ | ⟨x, h1⟩
    · exact ⟨.inl l, inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ l, h2⟩), singleton_subset_iff.2 h1⟩
    · let y : BoxVertex n := Function.update x τ ⟨lo τ, by omega⟩
      have h2 := (h1 (lo τ) (by omega) le_rfl hlo).2
      refine ⟨.inr y, inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ y, by simp [y], fun j hj ↦ ?_⟩),
        columnPart_subset.2 fun k hk h3 h4 ↦ ?_⟩
      · exact h2.2 j hj
      · rw [columnLink_update]
        exact (h1 k hk h3 h4).1
  · rw [sum_disjSum]
    simp

/-! ### One link -/

/-- An open link in the interior that does not have the direction `τ`, or an open part of the column
of `x` from `x` to one of the two faces. -/
def HasOpenHalf (τ : Fin 3) (lo hi : Fin 3 → ℕ) (x : BoxVertex n)
    (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Prop :=
  (∃ l ∈ innerSpaceLinks τ lo hi, .inr l ∈ O) ∨
    columnPart τ x (x τ) (hi τ) ⊆ O ∨ columnPart τ x (lo τ) (x τ) ⊆ O

theorem HasOpenHalf.mono {τ : Fin 3} {lo hi : Fin 3 → ℕ} {x : BoxVertex n}
    {O O' : Finset (BoxPlaq n ⊕ BoxLink n)} (h : O ⊆ O') (hO : HasOpenHalf τ lo hi x O) :
    HasOpenHalf τ lo hi x O' :=
  hO.imp (fun ⟨l, h1, h2⟩ ↦ ⟨l, h1, h h2⟩) (Or.imp (·.trans h) (·.trans h))

open scoped Classical in
/-- **The probability of an open half of a column.** -/
theorem hasOpenHalf_le {τ : Fin 3} {lo hi : Fin 3 → ℕ} (x : BoxVertex n)
    {p : BoxPlaq n ⊕ BoxLink n → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    ∑ O, bernoulli p O * (if HasOpenHalf τ lo hi x O then 1 else 0) ≤
      ∑ l ∈ innerSpaceLinks τ lo hi, p (.inr l) + (∏ e ∈ columnPart τ x (x τ) (hi τ), p e +
        ∏ e ∈ columnPart τ x (lo τ) (x τ), p e) := by
  refine (sum_bernoulli_exists_le hp hp1
    ((innerSpaceLinks τ lo hi).disjSum (univ : Finset Bool))
    (Sum.elim (fun l ↦ {.inr l}) fun b ↦ if b then columnPart τ x (x τ) (hi τ) else
      columnPart τ x (lo τ) (x τ)) fun O hO ↦ ?_).trans (le_of_eq ?_)
  · rcases hO with ⟨l, h1, h2⟩ | h1 | h1
    · exact ⟨.inl l, inl_mem_disjSum.2 h1, singleton_subset_iff.2 h2⟩
    · exact ⟨.inr true, inr_mem_disjSum.2 (mem_univ _), by simpa using h1⟩
    · exact ⟨.inr false, inr_mem_disjSum.2 (mem_univ _), by simpa using h1⟩
  · rw [sum_disjSum]
    simp

/-- **A closed link in the interior, if no half of the column is open**: the quotient is `1 / |B|`,
whatever elements outside of the interior are open. -/
theorem ratio_link_eq {τ : Fin 3} {lo hi : Fin 3 → ℕ} (hhi : hi τ ≤ n τ) {l : BoxLink n}
    (hl : ∀ j, lo j < (linkSrc l j : ℕ) ∧ (linkSrc l j : ℕ) < hi j)
    {O : Finset (BoxPlaq n ⊕ BoxLink n)} (hlO : .inr l ∉ O)
    (hO : ¬HasOpenHalf τ lo hi (linkSrc l) O) :
    ratio (groupFactor n B) (.inr l) O = (Nat.card B : ℝ)⁻¹ := by
  classical
  unfold HasOpenHalf at hO
  rw [not_or, not_or, columnPart_subset, columnPart_subset] at hO
  obtain ⟨hs, hup, hdown⟩ := hO
  set x := linkSrc l with hx
  -- the vertices of the column that are joined with `x` along the column
  let C : Set (BoxVertex n) := {y | (∀ j, j ≠ τ → y j = x j) ∧ ∀ k, ∀ h : k < n τ,
    ((x τ : ℕ) ≤ k ∧ k < y τ ∨ (y τ : ℕ) ≤ k ∧ k < x τ) → .inr (columnLink τ x k h) ∈ O}
  have hin : ∀ y ∈ C, ∀ j, lo j < (y j : ℕ) ∧ (y j : ℕ) < hi j := fun y hy j ↦ by
    by_cases hj : j = τ
    · subst hj
      constructor
      · by_contra h
        exact hdown fun k hk h1 h2 ↦ hy.2 k hk (.inr ⟨by omega, h2⟩)
      · by_contra h
        exact hup fun k hk h1 h2 ↦ hy.2 k hk (.inl ⟨h1, by omega⟩)
    · rw [hy.1 j hj]
      exact hl j
  have hcol : ∀ l' : BoxLink n, l'.val.2 = τ → (∀ j, j ≠ τ → linkSrc l' j = x j) → ∀ h,
      columnLink τ x (linkSrc l' τ) h = l' := fun l' h1 h2 h ↦ by
    refine Subtype.ext (Prod.ext (funext fun j ↦ ?_) h1.symm)
    by_cases hj : j = τ
    · subst hj; simp [columnLink, linkSrc]
    · simp only [columnLink, Function.update_of_ne hj]
      exact (h2 j hj).symm
  have hC : ∀ l', .inr l' ∈ O → (linkSrc l' ∈ C ↔ linkDst l' ∈ C) := fun l' hl' ↦ by
    by_cases hi' : InnerLink lo hi l'
    · have h1 : l'.val.2 = τ := by
        by_contra h
        exact hs ⟨l', mem_filter.2 ⟨mem_univ _, hi', h⟩, hl'⟩
      have e1 : ∀ j, j ≠ τ → linkDst l' j = linkSrc l' j := fun j hj ↦
        Function.update_of_ne (h1 ▸ hj) _ _
      have e2 : (linkDst l' τ : ℕ) = linkSrc l' τ + 1 := by
        subst h1; simp [linkDst, linkSrc, boxShift]
      have e3 : (∀ j, j ≠ τ → linkSrc l' j = x j) → ∀ h,
          .inr (columnLink τ x (linkSrc l' τ) h) ∈ O := fun h2 h ↦ by
        rw [hcol l' h1 h2]; exact hl'
      constructor
      · refine fun h ↦ ⟨fun j hj ↦ (e1 j hj).trans (h.1 j hj), fun k hk h2 ↦ ?_⟩
        by_cases h3 : k = linkSrc l' τ
        · subst h3; exact e3 h.1 hk
        · exact h.2 k hk (by omega)
      · intro h
        have h4 : ∀ j, j ≠ τ → linkSrc l' j = x j := fun j hj ↦ (e1 j hj).symm.trans (h.1 j hj)
        refine ⟨h4, fun k hk h2 ↦ ?_⟩
        by_cases h3 : k = linkSrc l' τ
        · subst h3; exact e3 h4 hk
        · exact h.2 k hk (by omega)
    · -- the vertices of the other links are not in the interior
      have h1 : ∀ y, linkSrc l' = y ∨ linkDst l' = y → y ∉ C := fun y hy hyC ↦ by
        have h2 := hin y hyC
        obtain ⟨j, hj⟩ := atFace_of_not_innerLink hi' hy fun j ↦ ⟨(h2 j).1.le, (h2 j).2.le⟩
        have := h2 j
        omega
      exact iff_of_false (h1 _ (.inl rfl)) (h1 _ (.inr rfl))
  have hxC : x ∈ C := ⟨fun _ _ ↦ rfl, fun k _ h ↦ by omega⟩
  have hyC : linkDst l ∉ C := fun h ↦ by
    by_cases h1 : l.val.2 = τ
    · have e2 : (linkDst l τ : ℕ) = x τ + 1 := by
        subst h1; simp [hx, linkDst, linkSrc, boxShift]
      have h2 : (x τ : ℕ) < n τ := (hl τ).2.trans_le hhi
      have h3 := h.2 (x τ) h2 (.inl ⟨le_rfl, by omega⟩)
      rw [hcol l h1 fun _ _ ↦ rfl] at h3
      exact hlO h3
    · have h2 := congrArg Fin.val (h.1 l.val.2 h1)
      simp [hx, linkDst, linkSrc, boxShift] at h2
  have h1 := ratio_eq_of_cluster (B := B) hC fun h ↦ hyC (h.1 hxC)
  have hB : (Nat.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [ratio, h1, div_mul_cancel_right₀ ((groupFactor n B).pos _).ne']

open scoped Classical in
/-- **The influence on a link.** See the module docstring. -/
theorem abs_mean_ratio_link_sub_le {τ : Fin 3} {lo hi : Fin 3 → ℕ} (hhi : hi τ ≤ n τ)
    {p : BoxPlaq n ⊕ BoxLink n → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {l : BoxLink n}
    (hl : ∀ j, lo j < (linkSrc l j : ℕ) ∧ (linkSrc l j : ℕ) < hi j) (hpl : p (.inr l) = 0) :
    |mean (groupFactor n B) p (ratio (groupFactor n B) (.inr l)) - (Nat.card B : ℝ)⁻¹| ≤
      ∑ O, bernoulli p O * if HasOpenHalf τ lo hi (linkSrc l) O then 1 else 0 := by
  have hB : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  refine abs_mean_sub_le_of_good hp hp1 ∅ (ratio_nonneg _) (ratio_le_one _) (by positivity)
    (inv_le_one_of_one_le₀ hB) (bad := HasOpenHalf τ lo hi (linkSrc l))
    (fun O O' h hO ↦ HasOpenHalf.mono h hO) fun O hO hbad ↦ ?_
  have h1 : .inr l ∉ O := fun h ↦ hO (by
    rw [weight, bernoulli, prod_eq_zero (mem_univ (.inr l)), zero_mul]
    rw [ite_eq_left h, hpl])
  rw [mean_outerValues_eq_of_agree (G := fun _ ↦ (Nat.card B : ℝ)⁻¹) fun A hA ↦ by
    rw [subset_empty.1 hA, empty_union, sdiff_empty, sdiff_empty]
    exact ratio_link_eq hhi hl h1 hbad]
  exact mean_const (SpinClusters.outerValues_nonneg _ hp _)
    (SpinClusters.outerValues_le_one _ hp1 _) _

end CubicCells

end LGT

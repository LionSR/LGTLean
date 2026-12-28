/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ExteriorFlux.Residue

/-!
# Quantitative separation from the exterior weight

For a dominant weight, subtracting the first `k` rows gives a vector `n`
of sum zero. Write `P j` for its prefix sums. The exact excess in the
normalization of arXiv:hep-lat/0107007v2, (56)–(59), is

    ‖n‖²/2 + P k + ∑ j, P j.

Every prefix is nonnegative. An extra box in the first row forces a
positive prefix at every index strictly between 0 and k. A negative last
row forces all indices strictly between k and N. This is the integer estimate
used to estimate the energy of a transverse cut.
-/

open Finset
noncomputable section

namespace LGT.RepFunctions

variable {N k : ℕ}

/-- Sum of the first `j` rows of a weight. -/
def rowSum (r : Fin N → ℝ) (j : ℕ) : ℝ := ∑ i, firstRows j i * r i

theorem rowSum_firstRows (hk : k < N) (j : ℕ) :
    rowSum (@firstRows N k) j = min (j : ℝ) k := by
  rw [← Nat.cast_min, ← sum_firstRows ((min_le_right j k).trans_lt hk)]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold firstRows
  split_ifs <;> first | norm_num; done | exfalso; omega

private theorem sum_pairwise {r : Fin N → ℝ} (hr : Antitone r) :
    ∑ i, ∑ j, |r i - r j| =
    2 * ∑ j : Fin N, (2 * rowSum r j.val - (∑ i, r i) + r j) := by
  let a := fun i j : Fin N ↦ (firstRows j.val i - firstRows i.val j) * r i
  have h : ∀ i j, |r i - r j| = a i j + a j i := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [a, firstRows, hij, not_lt.mpr hij.le,
        abs_of_nonneg (sub_nonneg.mpr (hr hij.le))]
      ring
    · simp [a]
    · simp [a, firstRows, hij, not_lt.mpr hij.le,
        abs_of_nonpos (sub_nonpos.mpr (hr hij.le))]
      ring
  have hj : ∀ j, ∑ i, a i j = 2 * rowSum r j.val - (∑ i, r i) + r j := by
    intro j
    have hu : ∀ i, a i j = 2 * (firstRows j.val i * r i) - r i +
        (if i = j then r i else 0) := by
      intro i
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [a, firstRows, hij, not_lt.mpr hij.le, hij.ne]
        ring
      · simp [a, firstRows]
      · simp [a, firstRows, hij, not_lt.mpr hij.le, hij.ne']
    simp only [hu, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ,
      ↓reduceIte, rowSum]
  simp only [h, sum_add_distrib]
  rw [sum_comm (f := a), ← two_mul]
  simp only [hj, sum_add_distrib]

/-- The diagonal shift cancels in the excess. Prefix sums account for the
linear part of the dominant weight formula. -/
theorem exteriorCasimir_excess {z : Fin N → ℝ} (hk : k < N) (hz : Antitone z)
    (hs : ∑ i, z i = k) :
    weightNumber (fun i ↦ z i - k / (N : ℝ)) - exteriorCasimir N k =
      (∑ i, (z i - firstRows k i) ^ 2) / 2 + (rowSum z k - k) +
        ∑ j : Fin N, (rowSum z j.val - min (j.val : ℝ) k) := by
  have he : ∑ i : Fin N, firstRows k i ^ 2 = k := by
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) (sum_firstRows hk)
    unfold firstRows
    split_ifs <;> norm_num
  rw [← weightNumber_exteriorWeight hk]
  simp only [weightNumber, exteriorWeight, sub_sub_sub_cancel_right,
    sum_pairwise hz, sum_pairwise (firstRows_antitone N k),
    sum_add_distrib, sum_sub_distrib, ← mul_sum, hs, sum_firstRows hk,
    rowSum_firstRows hk]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hs,
    sum_firstRows hk, he, mul_assoc, rowSum, mul_comm (z _) (firstRows k _)]
  ring

private theorem pair_norm {u : Fin N → ℝ} (hs : ∑ i, u i = 0)
    (hi : ∀ i, ∃ l : ℤ, u i = l) (hu : ∃ i, u i ≠ 0) : 2 ≤ ∑ i, u i ^ 2 := by
  obtain ⟨i, h⟩ := hu
  have hint : ∀ i, u i ≤ -1 ∨ u i = 0 ∨ 1 ≤ u i := fun j ↦ by
    obtain ⟨l, hl⟩ := hi j
    rw [hl]
    exact_mod_cast (show l ≤ -1 ∨ l = 0 ∨ 1 ≤ l by omega)
  rcases hint i with h₁ | h₁ | h₁
  · have hn : ∀ j ∈ (univ : Finset (Fin N)), 0 ≤ u j ^ 2 - u j := fun j _ ↦ by
      rcases hint j with h₂ | h₂ | h₂ <;> nlinarith
    have hx := single_le_sum hn (mem_univ i)
    rw [sum_sub_distrib, hs] at hx
    nlinarith
  · contradiction
  · have hn : ∀ j ∈ (univ : Finset (Fin N)), 0 ≤ u j ^ 2 + u j := fun j _ ↦ by
      rcases hint j with h₂ | h₂ | h₂ <;> nlinarith
    have hx := single_le_sum hn (mem_univ i)
    rw [sum_add_distrib, hs] at hx
    nlinarith

private theorem row_lower {z : Fin N → ℝ} (hz : Antitone z)
    (hs : ∑ i, z i = k) (hi : ∀ i, ∃ l : ℤ, z i = l) (j : Fin N) :
    0 ≤ rowSum z j.val - min (j.val : ℝ) k ∧
    (0 < j.val → (k < j.val ∨ ∃ i, 2 ≤ z i) → (j.val < k ∨ ∃ i, z i ≤ -1) →
      1 ≤ rowSum z j.val - min (j.val : ℝ) k) := by
  obtain ⟨l, hl⟩ := hi j
  rcases le_or_gt l 0 with h | h
  · have hj : z j ≤ 0 := hl ▸ (by exact_mod_cast h : (l : ℝ) ≤ 0)
    have hn : ∀ i ∈ (univ : Finset (Fin N)), 0 ≤ firstRows j.val i * z i - z i := by
      intro i _
      unfold firstRows
      split_ifs with he
      · simp
      simp only [zero_mul, zero_sub, neg_nonneg]
      exact (hz (le_of_not_gt he)).trans hj
    have hh := sum_nonneg hn
    rw [sum_sub_distrib, hs] at hh
    change 0 ≤ rowSum z j.val - k at hh
    have hb := min_le_right (j.val : ℝ) k
    refine ⟨by linarith, fun _ _ ht ↦ ?_⟩
    rcases ht with ht | ⟨i, ht⟩
    · have hlt : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast ht
      linarith [min_le_left (j.val : ℝ) k]
    · have he := single_le_sum hn (mem_univ (max i j))
      have ht' := (hz (le_max_left i j)).trans ht
      rw [sum_sub_distrib, hs, show firstRows j.val (max i j) = 0 from
        ite_eq_right (not_lt.mpr (Fin.le_def.mp (le_max_right i j))), zero_mul] at he
      unfold rowSum
      linarith only [he, ht', hb]
  · have hj : 1 ≤ z j := hl ▸ (by exact_mod_cast (show 1 ≤ l by omega) : (1 : ℝ) ≤ l)
    have hn : ∀ i ∈ (univ : Finset (Fin N)), 0 ≤ firstRows j.val i * z i - firstRows j.val i := by
      intro i _
      unfold firstRows
      split_ifs with he
      · rw [one_mul]
        exact sub_nonneg.mpr (hj.trans (hz (Fin.lt_def.mpr he).le))
      simp
    have hh := sum_nonneg hn
    rw [sum_sub_distrib, sum_firstRows j.isLt] at hh
    change 0 ≤ rowSum z j.val - j.val at hh
    have hb := min_le_left (j.val : ℝ) k
    refine ⟨by linarith, fun hpos ht _ ↦ ?_⟩
    rcases ht with ht | ⟨i, ht⟩
    · have hlt : (k : ℝ) + 1 ≤ j.val := by exact_mod_cast ht
      linarith [min_le_right (j.val : ℝ) k]
    · let i₀ : Fin N := ⟨0, hpos.trans j.isLt⟩
      have he := single_le_sum hn (mem_univ i₀)
      have ht' := ht.trans (hz (show i₀ ≤ i from Nat.zero_le _))
      rw [sum_sub_distrib, sum_firstRows j.isLt, show firstRows j.val i₀ = 1 from ite_eq_left hpos,
        one_mul] at he
      unfold rowSum
      linarith only [he, ht', hb]

/-- The gap to other highest weights of the same central character. The
first and last nonzero characters have the larger bound `N−1` for `N≥3`. -/
def exteriorSeparation (N k : ℕ) : ℕ :=
  min (if 2 ≤ k then k else N + 1) (if 2 ≤ N - k then N - k else N + 1)

theorem exteriorSeparation_ge_two (hk : k < N) : 2 ≤ exteriorSeparation N k := by
  unfold exteriorSeparation
  split_ifs <;> omega

private theorem norm_off_exterior {z : Fin N → ℝ} (hk : k < N)
    (hs : ∑ i, z i = k) (hi : ∀ i, ∃ l : ℤ, z i = l) (hne : z ≠ firstRows k) :
    2 ≤ ∑ i, (z i - firstRows k i) ^ 2 := by
  apply pair_norm
  · rw [sum_sub_distrib, hs, sum_firstRows hk, sub_self]
  · intro i
    obtain ⟨l, hl⟩ := hi i
    rw [hl, firstRows]
    split_ifs
    · exact ⟨l - 1, by push_cast; rfl⟩
    exact ⟨l, sub_zero _⟩
  · by_contra! h
    exact hne (funext fun i ↦ sub_eq_zero.mp (h i))

private theorem extremes {z : Fin N → ℝ} (hk : k < N)
    (hs : ∑ i, z i = k) (hi : ∀ i, ∃ l : ℤ, z i = l)
    (hp : (k : ℝ) ≤ rowSum z k)
    (hn : 2 ≤ ∑ i, (z i - firstRows k i) ^ 2) :
    (2 ≤ k ∧ ∃ i, 2 ≤ z i) ∨ (2 ≤ N - k ∧ ∃ i, z i ≤ -1) ∨
    (N = 2 ∧ k = 1 ∧ (∃ i, 2 ≤ z i) ∧ ∃ i, z i ≤ -1) := by
  have he : (∃ i, 2 ≤ z i) ∨ ∃ i, z i ≤ -1 := by
    by_contra! h
    have hq : ∑ i, z i ^ 2 ≤ k := by
      conv_rhs => rw [← hs]
      exact sum_le_sum fun i _ ↦ by
        obtain ⟨l, hl⟩ := hi i
        have h₁ : l < 2 := by exact_mod_cast (hl ▸ h.1 i : (l : ℝ) < 2)
        have h₂ : -1 < l := by exact_mod_cast (hl ▸ h.2 i : (-1 : ℝ) < l)
        rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> norm_num [hl]
    have he : ∑ i : Fin N, firstRows k i ^ 2 = k := by
      refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) (sum_firstRows hk)
      unfold firstRows
      split_ifs <;> norm_num
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, he,
      mul_comm (z _) (firstRows k _), ← mul_sum, mul_assoc] at hn
    unfold rowSum at hp
    linarith
  have h₁ : (∃ i, 2 ≤ z i) → 2 ≤ k ∨ ∃ i, z i ≤ -1 := by
    rintro ⟨i, hi'⟩
    refine or_iff_not_imp_right.mpr fun h ↦ ?_
    have hq : ∀ j ∈ (univ : Finset (Fin N)), 0 ≤ z j := fun j _ ↦ by
      obtain ⟨l, hl⟩ := hi j
      have hh := lt_of_not_ge (fun hh ↦ h ⟨j, hh⟩ : ¬z j ≤ -1)
      rw [hl] at hh ⊢
      have : -1 < l := by exact_mod_cast hh
      exact_mod_cast (show 0 ≤ l by omega)
    have hle := hi'.trans (single_le_sum hq (mem_univ i))
    rw [hs] at hle
    exact_mod_cast hle
  have h₂ : (∃ i, z i ≤ -1) → 2 ≤ N - k ∨ ∃ i, 2 ≤ z i := by
    rintro ⟨i, hi'⟩
    refine or_iff_not_imp_right.mpr fun h ↦ ?_
    have hq : ∀ j ∈ (univ : Finset (Fin N)), 0 ≤ 1 - z j := fun j _ ↦ by
      obtain ⟨l, hl⟩ := hi j
      have hh := lt_of_not_ge (fun hh ↦ h ⟨j, hh⟩ : ¬2 ≤ z j)
      rw [hl] at hh ⊢
      have : l < 2 := by exact_mod_cast hh
      exact sub_nonneg.mpr (by exact_mod_cast (show l ≤ 1 by omega))
    have hle := (show 2 ≤ 1 - z i by linarith).trans (single_le_sum hq (mem_univ i))
    rw [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Nat.cast_sub hk.le] at hle
    exact_mod_cast hle
  by_cases hA : 2 ≤ k ∧ ∃ i, 2 ≤ z i
  · exact .inl hA
  by_cases hB : 2 ≤ N - k ∧ ∃ i, z i ≤ -1
  · exact .inr (.inl hB)
  obtain ⟨ha, hb⟩ : (∃ i, 2 ≤ z i) ∧ ∃ i, z i ≤ -1 := by tauto
  have hka : ¬ 2 ≤ k := fun h ↦ hA ⟨h, ha⟩
  have hkb : ¬ 2 ≤ N - k := fun h ↦ hB ⟨h, hb⟩
  have hbig : 2 ≤ N := by
    obtain ⟨i, h⟩ := ha
    obtain ⟨j, h'⟩ := hb
    have : i ≠ j := by rintro rfl; linarith
    omega
  exact .inr (.inr ⟨by omega, by omega, ha, hb⟩)

/-- A nonminimal integral dominant weight of a fixed central character costs
at least `exteriorSeparation N k` more than the minimum. -/
theorem exteriorCasimir_gap {z : Fin N → ℝ} (hk : k < N) (hz : Antitone z)
    (hs : ∑ i, z i = k) (hi : ∀ i, ∃ l : ℤ, z i = l) (hne : z ≠ firstRows k) :
    exteriorCasimir N k + exteriorSeparation N k ≤
      weightNumber (fun i ↦ z i - k / (N : ℝ)) := by
  let P := fun j : Fin N ↦ rowSum z j.val - min (j.val : ℝ) k
  have hn := norm_off_exterior hk hs hi hne
  have he := exteriorCasimir_excess hk hz hs
  have hp := row_lower hz hs hi
  have hx : (k : ℝ) ≤ rowSum z k := by
    have h := (hp ⟨k, hk⟩).1
    simpa only [min_self, sub_nonneg] using h
  have hv : ∀ j, 0 ≤ P j := fun j ↦ (hp j).1
  change _ = _ + ∑ j, P j at he
  rcases extremes hk hs hi hx hn with ⟨h, ha⟩ | ⟨h, hb⟩ | ⟨hN, h1, ha, hb⟩
  · have hle : exteriorSeparation N k ≤ k := by
      unfold exteriorSeparation
      rw [ite_eq_left h]
      exact min_le_left _ _
    have hl : ∑ j : Fin N, (firstRows k j - firstRows 1 j) ≤ ∑ j, P j := by
      refine sum_le_sum fun j _ ↦ ?_
      unfold firstRows
      split_ifs with hj hj' hj' <;> try linarith [hv j]
      rw [sub_zero]
      exact (hp j).2 (by omega) (.inr ha) (.inl hj)
    rw [sum_sub_distrib, sum_firstRows hk, sum_firstRows (show 1 < N by omega),
      Nat.cast_one] at hl
    linarith [Nat.cast_le (α := ℝ) |>.mpr hle]
  · have hle : exteriorSeparation N k ≤ N - k := by
      unfold exteriorSeparation
      rw [ite_eq_left h]
      exact min_le_right _ _
    have hl : ∑ j : Fin N, (1 - firstRows (k + 1) j) ≤ ∑ j, P j := by
      refine sum_le_sum fun j _ ↦ ?_
      unfold firstRows
      split_ifs with hj
      · linarith [hv j]
      rw [sub_zero]
      exact (hp j).2 (by omega) (.inl (by omega)) (.inr hb)
    rw [sum_sub_distrib, sum_firstRows (show k + 1 < N by omega), Nat.cast_add, Nat.cast_one,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hl
    have hle' : (exteriorSeparation N k : ℝ) ≤ N - (k : ℝ) := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast hle
    linarith
  · have hu : 1 ≤ P ⟨k, hk⟩ := (hp ⟨k, hk⟩).2 (by simp [h1]) (.inr ha) (.inr hb)
    have hl := hu.trans (single_le_sum (fun j _ ↦ hv j) (mem_univ _))
    simp only [P, min_self] at hu
    have h₃ : (exteriorSeparation N k : ℝ) = 3 := by norm_num [hN, h1, exteriorSeparation]
    linarith

end LGT.RepFunctions

end

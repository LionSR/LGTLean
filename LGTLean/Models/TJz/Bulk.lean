/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TJz.TimeAverage

/-!
# The conjectured time average fails in the bulk of the `t-J_z` chain

The source, arXiv:1910.06341v2, `sliom_0220.tex`, conjectures (lines 994-998) that in the limit
`L → ∞` the time average `A_ij` of the correlation of the spins on the sites `i` and `j` of the open
`t-J_z` chain at infinite temperature is the contribution `C_ij` of the spins `q_k` of the fermions
(`conjectured`), and finds numerically (line 1006) that `Σ_i (A_ij - C_ij)²` "decreases with system
size, approximately as `1/L`".

For all `t` and `J_z`, and all `0 < ε`:

* `eventually_le_timeAverage`: for large `L` and `ε L ≤ j ≤ (1 - ε) L`, `A_jj ≥ (1 + ε / 30) C_jj`.
  So the conjecture fails in the bulk in the relative sense. Both sides tend to zero there, so that
  it is not contradicted if only the limit of each entry is meant;
* `eventually_le_sum_window`: the sum of `(A_ij - C_ij)²` over all `i` and over the `j` in a window
  of about `60 √L / ε` sites in the bulk is at least a constant `c > 0`. So the mean over the window
  of `Σ_i (A_ij - C_ij)²` is at least of the order `L^{-1/2}`, and it does not decrease as `1/L`
  (`eventually_exists_le_row`).

Sites at a fixed distance from the left end are not affected.

What was known: arXiv:2108.10324v2, `draft_fragmentation.tex`, lines 1858 and 1869, has the
contribution of all conserved patterns of spins to `A_jj` and its asymptotics by a saddle point
approximation, which gives the factor `1 / √(1 - j / L)` between `A_jj`, at least, and `C_jj`. The
constant `1 + ε / 30` here is not sharp. -/

open Finset Filter Topology

namespace LGT.TJz

/-! ### The configurations with few fermions -/

theorem sum_few_le {L k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hk : dev L k ≤ -(θ * L)) :
    ∑ n ∈ range (L + 1) with n ≤ k, occ L n ≤ 2 / (9 * θ ^ 2 * L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine (sum_occ_far_le L (d := θ * L) (by positivity) _ fun n hn ↦ ?_).trans (le_of_eq ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hn
    refine ⟨Nat.lt_succ_iff.1 (mem_range.1 h1), ?_⟩
    have h3 : dev L n ≤ dev L k := by
      unfold dev
      have : (n : ℝ) ≤ k := by exact_mod_cast h2
      linarith
    rw [abs_of_nonpos (by nlinarith [mul_pos hθ hL'])]
    linarith
  · field_simp

theorem half_le_aboveProb {L k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hL : 1 ≤ θ ^ 2 * L)
    (hk : dev L k ≤ -(θ * L)) : 1 / 2 ≤ aboveProb L k := by
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · norm_num at hL
    · exact h
  have h1 := sum_few_le hθ hL0 hk
  have h2 : aboveProb L k + ∑ n ∈ range (L + 1) with n ≤ k, occ L n = 1 := by
    rw [← sum_occ L, aboveProb, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases h : k < n
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have h3 : 2 / (9 * θ ^ 2 * L) ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- The number of fermions is almost independent of the condition that there are more than `k`. -/
theorem shift_sq_le {L k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hL : 1 ≤ θ ^ 2 * L)
    (hk : dev L k ≤ -(θ * L)) : shift L k ^ 2 ≤ 1 / (4 * θ ^ 2) := by
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · norm_num at hL
    · exact h
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hP := half_le_aboveProb hθ hL hk
  have hfew := sum_few_le hθ hL0 hk
  set s := {n ∈ range (L + 1) | n ≤ k}
  have h1 : ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * dev L n) =
      -∑ n ∈ s, occ L n * dev L n := by
    rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ (sum_occ_mul_dev L)
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases h : k < n
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have h2 : (∑ n ∈ s, occ L n * dev L n) ^ 2 ≤
      (∑ n ∈ s, occ L n) * ∑ n ∈ s, occ L n * dev L n ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun n _ ↦ occ_nonneg L n)
      (fun n _ ↦ mul_nonneg (occ_nonneg L n) (sq_nonneg _)) fun n _ ↦ le_of_eq (by ring)
  have h3 : ∑ n ∈ s, occ L n * dev L n ^ 2 ≤ 2 / 9 * L := by
    rw [← sum_occ_mul_dev_sq]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦
      mul_nonneg (occ_nonneg L n) (sq_nonneg _)
  have h4 : (∑ n ∈ s, occ L n * dev L n) ^ 2 ≤ 2 / (9 * θ ^ 2 * L) * (2 / 9 * L) :=
    h2.trans (mul_le_mul hfew h3 (sum_nonneg fun n _ ↦ mul_nonneg (occ_nonneg L n) (sq_nonneg _))
      (by positivity))
  have h5 : 2 / (9 * θ ^ 2 * L) * (2 / 9 * L) = 4 / (81 * θ ^ 2) := by field_simp; ring
  rw [shift, h1, div_pow, neg_sq, div_le_iff₀ (by positivity)]
  have h6 : (1 / 2 : ℝ) ^ 2 ≤ aboveProb L k ^ 2 := pow_le_pow_left₀ (by norm_num) hP 2
  calc (∑ n ∈ s, occ L n * dev L n) ^ 2 ≤ 4 / (81 * θ ^ 2) := h4.trans h5.le
    _ ≤ 1 / (4 * θ ^ 2) * (1 / 2) ^ 2 := by
      rw [show 1 / (4 * θ ^ 2) * (1 / 2 : ℝ) ^ 2 = 1 / (16 * θ ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hθ]
    _ ≤ _ := by gcongr

/-! ### One site in the bulk -/

section Site

variable {L j : ℕ} {ε : ℝ}

/-- For a site `j` in the bulk, the fermions with more than about `2 L / 3` fermions before them are
far from their typical number `2 j / 3`. -/
theorem le_dev_of_far (hj : (j : ℝ) ≤ (1 - ε) * L) {k : ℕ} (hk : -(ε / 3 * L) < dev L k) :
    ε / 3 * L ≤ dev j k := by
  rw [dev] at *
  linarith

theorem sum_far_occ_le (hε : 0 < ε) (hL : 0 < L) (hjL : j ≤ L) (hj : (j : ℝ) ≤ (1 - ε) * L) :
    ∑ k ∈ range (j + 1) with ¬dev L k ≤ -(ε / 3 * L), occ j k ≤ 2 / (ε ^ 2 * L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hjL' : (j : ℝ) ≤ L := by exact_mod_cast hjL
  refine (sum_occ_far_le j (d := ε / 3 * L) (by positivity) _ fun k hk ↦ ?_).trans ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hk
    exact ⟨Nat.lt_succ_iff.1 (mem_range.1 h1),
      (le_dev_of_far hj (not_le.1 h2)).trans (le_abs_self _)⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 / 9 * (j : ℝ) * (ε ^ 2 * L) ≤ 2 / 9 * (L : ℝ) * (ε ^ 2 * L) := by gcongr
      _ = 2 * (ε / 3 * L) ^ 2 := by ring

theorem far_sq_le (hε : 0 < ε) (hL : 0 < L) (hjL : j ≤ L) (hj : (j : ℝ) ≤ (1 - ε) * L) :
    ∑ k ∈ range (j + 1) with ¬dev L k ≤ -(ε / 3 * L), occ j k ^ 2 * dev j k ^ 2 ≤ 1 / ε ^ 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hjL' : (j : ℝ) ≤ L := by exact_mod_cast hjL
  have hfar := sum_far_occ_le hε hL hjL hj
  set s := {k ∈ range (j + 1) | ¬dev L k ≤ -(ε / 3 * L)}
  calc ∑ k ∈ s, occ j k ^ 2 * dev j k ^ 2
      ≤ ∑ k ∈ s, 2 / (ε ^ 2 * L) * (occ j k * dev j k ^ 2) := by
        refine sum_le_sum fun k hk ↦ ?_
        have h1 : occ j k ≤ 2 / (ε ^ 2 * L) :=
          (single_le_sum (fun n _ ↦ occ_nonneg j n) hk).trans hfar
        have h2 := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (occ_nonneg j k) (sq_nonneg (dev j k)))
        linarith
    _ ≤ 2 / (ε ^ 2 * L) * (2 / 9 * j) := by
        rw [← mul_sum, ← sum_occ_mul_dev_sq]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun n _ _ ↦ mul_nonneg (occ_nonneg j n) (sq_nonneg _)) (by positivity)
    _ ≤ 2 / (ε ^ 2 * L) * (2 / 9 * L) := by gcongr
    _ = 4 / 9 * (1 / ε ^ 2) := by field_simp; ring
    _ ≤ 1 / ε ^ 2 := by
        have : 0 ≤ 1 / ε ^ 2 := by positivity
        linarith

/-- The overlap with the further conserved quantities, for the fermions in the bulk. -/
theorem extra_sq_ge (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ (ε / 3) ^ 2 * L) {k : ℕ}
    (hk : dev L k ≤ -(ε / 3 * L)) :
    4 / 9 * (occ j k ^ 2 * dev j k ^ 2 / 2 - 9 / ε ^ 2 * occ j k ^ 2) ≤ extra L j k ^ 2 := by
  have h1 := shift_sq_le (by positivity : 0 < ε / 3) hL hk
  have h2 : (shift L k - 1 / 3) ^ 2 ≤ 9 / ε ^ 2 := by
    have h3 : 1 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_one₀ hε.le hε1
    have h4 : 1 / (4 * (ε / 3) ^ 2) = 9 / 4 * (1 / ε ^ 2) := by field_simp; ring
    have h5 : 9 / ε ^ 2 = 9 * (1 / ε ^ 2) := by ring
    rw [h4] at h1
    rw [h5]
    linarith [sq_nonneg (shift L k + 1 / 3)]
  have h6 : dev j k ^ 2 / 2 - 9 / ε ^ 2 ≤ (dev j k + 1 / 3 - shift L k) ^ 2 := by
    linarith [sq_nonneg (dev j k - 2 * (shift L k - 1 / 3))]
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (occ j k))
  rw [extra, siteProb]
  linear_combination (4 / 9 : ℝ) * h7

/-- The further contribution to the time average for a site in the bulk. -/
theorem sum_extra_sq_ge (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ (ε / 3) ^ 2 * L)
    (hj1 : 1 ≤ j) (hjL : j < L) (hj' : ε * L ≤ j) (hj : (j : ℝ) ≤ (1 - ε) * L)
    (hbig : 1 / 5 + 5 * √L / (2 * ε ^ 2) + 9 / ε ^ 2 ≤ ε * L / 60) :
    4 / 9 * (j / 60 * sumSq j) ≤ ∑ k ∈ range L, extra L j k ^ 2 := by
  have hL0 : 0 < L := by omega
  have hS := sumSq_nonneg j
  set s := {k ∈ range (j + 1) | dev L k ≤ -(ε / 3 * L)} with hs
  have h1 : ∑ k ∈ s, 4 / 9 * (occ j k ^ 2 * dev j k ^ 2 / 2 - 9 / ε ^ 2 * occ j k ^ 2) ≤
      ∑ k ∈ range L, extra L j k ^ 2 := by
    refine (sum_le_sum fun k hk ↦ extra_sq_ge hε hε1 hL (mem_filter.1 hk).2).trans ?_
    refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ sq_nonneg _
    have := mem_range.1 (mem_filter.1 hk).1
    exact mem_range.2 (by omega)
  refine le_trans ?_ h1
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← sum_div]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2 : ∑ k ∈ s, occ j k ^ 2 ≤ sumSq j :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have h3 := sum_filter_add_sum_filter_not (range (j + 1)) (fun k ↦ dev L k ≤ -(ε / 3 * L))
    fun k ↦ occ j k ^ 2 * dev j k ^ 2
  rw [← hs] at h3
  have h4 := far_sq_le hε hL0 hjL.le hj
  have h5 := sum_sq_mul_dev_ge j
  have h6 : 1 / ε ^ 2 ≤ 5 * √L / ε ^ 2 * sumSq j := by
    have h7 := le_sqrt_mul_sum_sq hj1
    have h8 : √(j : ℝ) ≤ √L := Real.sqrt_le_sqrt (by exact_mod_cast hjL.le)
    have h9 : 5 * √(j : ℝ) * sumSq j ≤ 5 * √L * sumSq j := by gcongr
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  have h10 : 9 / ε ^ 2 * ∑ k ∈ s, occ j k ^ 2 ≤ 9 / ε ^ 2 * sumSq j := by gcongr
  have h11 : (1 / 5 + 5 * √L / (2 * ε ^ 2) + 9 / ε ^ 2) * sumSq j ≤ j / 60 * sumSq j := by
    refine mul_le_mul_of_nonneg_right (hbig.trans ?_) hS
    linarith
  have h12 : 5 * √L / (2 * ε ^ 2) * sumSq j = 5 * √L / ε ^ 2 * sumSq j / 2 := by ring
  linarith

/-- The conjectured value for a site in the bulk. -/
theorem conjectured_le (hε : 0 < ε) (hL : 1 ≤ (ε / 3) ^ 2 * L) (hj1 : 1 ≤ j) (hjL : j < L)
    (hj : (j : ℝ) ≤ (1 - ε) * L) (hbig : 60 * √L ≤ ε ^ 2 * L) :
    conjectured L j j ≤ sumSq j := by
  have hL0 : 0 < L := by omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hsub : conjectured L j j =
      ∑ k ∈ range (j + 1), siteProb j k * siteProb j k / aboveProb L k := by
    refine (sum_subset (fun k hk ↦ ?_) fun k _ hk ↦ ?_).symm
    · have := mem_range.1 hk
      exact mem_range.2 (by omega)
    · rw [siteProb, occ_eq_zero (by simpa using hk)]
      simp
  rw [hsub, ← sum_filter_add_sum_filter_not (range (j + 1)) fun k ↦ dev L k ≤ -(ε / 3 * L)]
  have h1 : ∑ k ∈ range (j + 1) with dev L k ≤ -(ε / 3 * L),
      siteProb j k * siteProb j k / aboveProb L k ≤ 8 / 9 * sumSq j := by
    rw [sumSq, mul_sum]
    refine (sum_le_sum fun k hk ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦ by positivity)
    have hP := half_le_aboveProb (by positivity : 0 < ε / 3) hL (mem_filter.1 hk).2
    rw [div_le_iff₀ (by linarith), siteProb]
    have := mul_le_mul_of_nonneg_left hP (show 0 ≤ 8 / 9 * occ j k ^ 2 by positivity)
    linarith
  have h2 : ∑ k ∈ range (j + 1) with ¬dev L k ≤ -(ε / 3 * L),
      siteProb j k * siteProb j k / aboveProb L k ≤ 2 / 3 * (2 / (ε ^ 2 * L)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_far_occ_le hε hL0 hjL.le hj)
      (by norm_num : (0 : ℝ) ≤ 2 / 3))
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have h3 := siteProb_le_aboveProb (⟨j, hjL⟩ : Fin L) k
    have h4 : 0 ≤ siteProb j k := mul_nonneg (by norm_num) (occ_nonneg j k)
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right h4 (div_le_one_of_le₀ h3 (aboveProb_nonneg L k))
  have h5 : 2 / 3 * (2 / (ε ^ 2 * L)) ≤ 1 / 9 * sumSq j := by
    have h7 := le_sqrt_mul_sum_sq hj1
    have h8 : √(j : ℝ) ≤ √L := Real.sqrt_le_sqrt (by exact_mod_cast hjL.le)
    have hS := sumSq_nonneg j
    have h9 : 5 * √(j : ℝ) * sumSq j ≤ 5 * √L * sumSq j := by gcongr
    have h10 := mul_le_mul_of_nonneg_right hbig hS
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  linarith

end Site

/-- The conditions for large `L`. -/
theorem eventually_large {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop,
    1 ≤ (ε / 3) ^ 2 * (L : ℝ) ∧ 60 * √(L : ℝ) ≤ ε ^ 2 * L ∧
      1 / 5 + 5 * √(L : ℝ) / (2 * ε ^ 2) + 9 / ε ^ 2 ≤ ε * L / 60 ∧ 24 ≤ ε * (L : ℝ) := by
  have hL : Tendsto (fun L : ℕ ↦ (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun L : ℕ ↦ √(L : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  filter_upwards [hL.eventually_ge_atTop (1 / (ε / 3) ^ 2), hs.eventually_ge_atTop (60 / ε ^ 2),
    hs.eventually_ge_atTop ((5 / (2 * ε ^ 2) + (1 / 5 + 9 / ε ^ 2)) * (60 / ε)),
    hL.eventually_ge_atTop (24 / ε), hs.eventually_ge_atTop 1] with L h1 h2 h3 h4 h5
  have hsq : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt (Nat.cast_nonneg L)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at h1
    linarith
  · rw [div_le_iff₀ (by positivity)] at h2
    calc 60 * √(L : ℝ) ≤ √(L : ℝ) * ε ^ 2 * √(L : ℝ) := by gcongr
      _ = ε ^ 2 * L := by linear_combination ε ^ 2 * hsq
  · have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ √(L : ℝ) * (ε / 60) by positivity)
    have h7 : (5 / (2 * ε ^ 2) + (1 / 5 + 9 / ε ^ 2)) * (60 / ε) * (√(L : ℝ) * (ε / 60)) =
        5 * √(L : ℝ) / (2 * ε ^ 2) + (1 / 5 + 9 / ε ^ 2) * √(L : ℝ) := by field_simp
    have h8 : √(L : ℝ) * (√(L : ℝ) * (ε / 60)) = ε * L / 60 := by
      linear_combination ε / 60 * hsq
    rw [h7, h8] at h6
    have h9 : 1 / 5 + 9 / ε ^ 2 ≤ (1 / 5 + 9 / ε ^ 2) * √(L : ℝ) :=
      le_mul_of_one_le_right (by positivity) h5
    linarith
  · rw [div_le_iff₀ hε] at h4
    linarith

/-- **The conjecture fails in the bulk in the relative sense.** For every `ε > 0` and every large
`L`, for all `t` and `J_z`, the time average of the autocorrelation of the spin on a site `j` with
`ε L ≤ j ≤ (1 - ε) L` is at least `1 + ε / 30` times the conjectured value. -/
theorem eventually_le_timeAverage {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop,
    ∀ (t J : ℝ) (A : Fin L → Fin L → ℝ),
      (∀ i j, Tendsto (fun T ↦ timeMean t J T i j) atTop (𝓝 (A i j))) →
      ∀ j : Fin L, ε * L ≤ (j : ℕ) → ((j : ℕ) : ℝ) ≤ (1 - ε) * L →
        (1 + ε / 30) * conjectured L j j ≤ A j j := by
  filter_upwards [eventually_large hε] with L ⟨h1, h2, h3, h4⟩ t J A hA j hj hj'
  have hL' : (0 : ℝ) < L := by
    by_contra h
    have : (L : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg L)
    rw [this] at h4
    norm_num at h4
  have hε1 : ε ≤ 1 := by
    have : ε * L ≤ (1 - ε) * L := hj.trans hj'
    have := le_of_mul_le_mul_right this hL'
    linarith
  have hj1 : 1 ≤ (j : ℕ) := by
    have : (0 : ℝ) < (j : ℕ) := by linarith
    exact_mod_cast this
  have h5 := le_sum_timeAverage hA (Pi.single j 1)
  have e1 (k : ℕ) : ∑ i, (Pi.single j (1 : ℝ) : Fin L → ℝ) i * extra L i k = extra L j k := by
    rw [sum_eq_single_of_mem j (mem_univ j) fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_mul],
      Pi.single_eq_same, one_mul]
  have e2 : ∑ i, ∑ l, (Pi.single j (1 : ℝ) : Fin L → ℝ) i * (Pi.single j (1 : ℝ) : Fin L → ℝ) l *
      (A i l - conjectured L i l) = A j j - conjectured L j j := by
    rw [sum_eq_single_of_mem j (mem_univ j) fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi],
      sum_eq_single_of_mem j (mem_univ j) fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]]
    simp
  simp only [e1] at h5
  rw [e2] at h5
  have h6 := sum_extra_sq_ge hε hε1 h1 hj1 j.isLt hj hj' h3
  have h7 := conjectured_le hε h1 hj1 j.isLt hj' h2
  have hS := sumSq_nonneg (j : ℕ)
  have h8 : ε / 30 * sumSq j ≤ 9 / (2 * L) * ∑ k ∈ range L, extra L j k ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 (by positivity))
    have e3 : 9 / (2 * (L : ℝ)) * (4 / 9 * (((j : ℕ) : ℝ) / 60 * sumSq j)) =
        ((j : ℕ) : ℝ) / L / 30 * sumSq j := by field_simp; ring
    rw [e3]
    have : ε ≤ ((j : ℕ) : ℝ) / L := by rwa [le_div_iff₀ hL']
    gcongr
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ ε / 30 by positivity)
  linarith

/-! ### A window in the bulk -/

theorem sum_Ico_extra (L a w k : ℕ) : ∑ j ∈ Ico a (a + w), extra L j k =
    2 / 3 * (((a + w : ℕ) : ℝ) - k) * occ (a + w) k - 2 / 3 * ((a : ℝ) - k) * occ a k -
      shift L k * ∑ j ∈ Ico a (a + w), siteProb j k := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih]
    have h := telescope (a + w) k
    simp only [extra, siteProb] at h ⊢
    linear_combination -h

theorem sum_near_first_ge {a w : ℕ} (ha : 12 ≤ a) (hw : 2 * w ≤ a) (hw6 : 6 * (a : ℝ) ≤ w ^ 2) :
    a ^ 2 / 162 * sumSq a ≤ ∑ k ∈ range (a + 1) with dev a k ≤ w / 3,
      (2 / 3 * ((a : ℝ) - k) * occ a k) ^ 2 := by
  have ha' : (12 : ℝ) ≤ a := by exact_mod_cast ha
  have hw' : 2 * (w : ℝ) ≤ a := by exact_mod_cast hw
  have hS := sumSq_nonneg a
  have hw0 : (0 : ℝ) < w ^ 2 := by linarith
  have h1 := sum_filter_add_sum_filter_not (range (a + 1)) (fun k ↦ dev a k ≤ w / 3)
    fun k ↦ occ a k ^ 2
  have h2 : ∑ k ∈ range (a + 1) with ¬dev a k ≤ w / 3, occ a k ^ 2 ≤ sumSq a / 2 := by
    have h3 : (w : ℝ) ^ 2 * ∑ k ∈ range (a + 1) with ¬dev a k ≤ w / 3, occ a k ^ 2 ≤
        9 * ∑ k ∈ range (a + 1), occ a k ^ 2 * dev a k ^ 2 := by
      rw [mul_sum, mul_sum]
      refine (sum_le_sum fun k hk ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦ by positivity)
      have h4 := not_le.1 (mem_filter.1 hk).2
      have h5 : ((w : ℝ) / 3) ^ 2 ≤ dev a k ^ 2 := pow_le_pow_left₀ (by positivity) h4.le 2
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (occ a k))
      linarith
    have h7 := sum_sq_mul_dev_le ha
    have h8 : (2 / 3 * (a : ℝ) + 4) * sumSq a ≤ a * sumSq a := by gcongr; linarith
    have h9 := mul_le_mul_of_nonneg_right hw6 hS
    refine le_of_mul_le_mul_left ?_ hw0
    linarith
  have h10 : (a : ℝ) ^ 2 / 81 * ∑ k ∈ range (a + 1) with dev a k ≤ w / 3, occ a k ^ 2 ≤
      ∑ k ∈ range (a + 1) with dev a k ≤ w / 3, (2 / 3 * ((a : ℝ) - k) * occ a k) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have h4 := (mem_filter.1 hk).2
    have h5 : (a : ℝ) / 6 ≤ a - k := by rw [dev] at h4; linarith
    have h6 : ((a : ℝ) / 6) ^ 2 ≤ (a - k) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (occ a k))
    linarith
  have h11 : sumSq a / 2 ≤ ∑ k ∈ range (a + 1) with dev a k ≤ w / 3, occ a k ^ 2 := by
    have : ∑ k ∈ range (a + 1), occ a k ^ 2 = sumSq a := rfl
    linarith
  have h12 := mul_le_mul_of_nonneg_left h11 (show 0 ≤ (a : ℝ) ^ 2 / 81 by positivity)
  linarith

theorem sum_near_last_le {L a w : ℕ} (ha : 12 ≤ a) (hw : 0 < w) (hL : a + w ≤ L) :
    ∑ k ∈ range (a + 1) with dev a k ≤ w / 3,
      (2 / 3 * (((a + w : ℕ) : ℝ) - k) * occ (a + w) k) ^ 2 ≤
        4 / 3 * (L ^ 3 / w ^ 2) * sumSq a := by
  have hS := sumSq_nonneg (a + w)
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hbL : ((a + w : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
  have hb12 : (12 : ℝ) ≤ ((a + w : ℕ) : ℝ) := by exact_mod_cast (by omega : 12 ≤ a + w)
  have h1 : ∑ k ∈ range (a + 1) with dev a k ≤ w / 3,
      (2 / 3 * (((a + w : ℕ) : ℝ) - k) * occ (a + w) k) ^ 2 ≤
      4 * L ^ 2 / w ^ 2 * ∑ k ∈ range (a + w + 1), occ (a + w) k ^ 2 * dev (a + w) k ^ 2 := by
    rw [mul_sum]
    refine (sum_le_sum fun k hk ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      fun k _ _ ↦ by positivity)
    · obtain ⟨h2, h3⟩ := mem_filter.1 hk
      have h4 : (k : ℝ) ≤ ((a + w : ℕ) : ℝ) := by
        exact_mod_cast (by have := mem_range.1 h2; omega : k ≤ a + w)
      have h5 : (((a + w : ℕ) : ℝ) - k) ^ 2 ≤ L ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]) 2
      have h6 : dev (a + w) k ≤ -(w / 3) := by
        rw [dev] at h3 ⊢
        push_cast
        linarith
      have h7 : ((w : ℝ) / 3) ^ 2 ≤ dev (a + w) k ^ 2 := by
        rw [← neg_sq (dev (a + w) k)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h8 : (1 : ℝ) ≤ 9 / w ^ 2 * dev (a + w) k ^ 2 := by
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        linarith
      calc (2 / 3 * (((a + w : ℕ) : ℝ) - k) * occ (a + w) k) ^ 2 =
            4 / 9 * (((a + w : ℕ) : ℝ) - k) ^ 2 * occ (a + w) k ^ 2 * 1 := by ring
        _ ≤ 4 / 9 * L ^ 2 * occ (a + w) k ^ 2 * (9 / w ^ 2 * dev (a + w) k ^ 2) := by gcongr
        _ = _ := by ring
    · have := mem_range.1 (mem_filter.1 hk).1
      exact mem_range.2 (by omega)
  have h9 := sum_sq_mul_dev_le (show 12 ≤ a + w by omega)
  have h10 : (2 / 3 * ((a + w : ℕ) : ℝ) + 4) * sumSq (a + w) ≤ L * sumSq a :=
    mul_le_mul (by linarith) (sumSq_antitone (by omega)) hS (by positivity)
  refine h1.trans ?_
  calc 4 * (L : ℝ) ^ 2 / w ^ 2 * ∑ k ∈ range (a + w + 1), occ (a + w) k ^ 2 * dev (a + w) k ^ 2 ≤
        4 * (L : ℝ) ^ 2 / w ^ 2 * (L * sumSq a / 3) := by gcongr; linarith
    _ = _ := by ring

theorem sum_near_shift_le (a w : ℕ) :
    ∑ k ∈ range (a + 1) with dev a k ≤ w / 3, (∑ j ∈ Ico a (a + w), siteProb j k) ^ 2 ≤
      4 / 9 * w ^ 2 * sumSq a := by
  calc ∑ k ∈ range (a + 1) with dev a k ≤ w / 3, (∑ j ∈ Ico a (a + w), siteProb j k) ^ 2
      ≤ ∑ k ∈ range (a + 1) with dev a k ≤ w / 3,
          (w : ℝ) * ∑ j ∈ Ico a (a + w), siteProb j k ^ 2 := by
        refine sum_le_sum fun k _ ↦ ?_
        have h := sq_sum_le_card_mul_sum_sq (s := Ico a (a + w)) (f := fun j ↦ siteProb j k)
        rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at h
    _ = (w : ℝ) * ∑ j ∈ Ico a (a + w), ∑ k ∈ range (a + 1) with dev a k ≤ w / 3,
          siteProb j k ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ (w : ℝ) * ∑ j ∈ Ico a (a + w), 4 / 9 * sumSq a := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ ?_) (Nat.cast_nonneg w)
        have hj' := (mem_Ico.1 hj).1
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (sumSq_antitone hj') (by norm_num))
        rw [sumSq, mul_sum]
        refine le_trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_)) (sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ ?_) fun k _ _ ↦ by positivity)
        · rw [siteProb]; ring
        · have := mem_range.1 (mem_filter.1 hk).1
          exact mem_range.2 (by omega)
    _ = _ := by rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]; ring

/-- The further contribution to the time average for the total spin of a window. -/
theorem sum_window_extra_ge {ε : ℝ} {L a w : ℕ} (hε : 0 < ε)
    (hL : 1 ≤ (ε / 3) ^ 2 * L) (ha : 12 ≤ a) (hw : 2 * w ≤ a) (haL : ε * L ≤ a)
    (hbL : ((a + w : ℕ) : ℝ) ≤ (1 - ε) * L) (hw1 : 3600 * L ≤ ε ^ 2 * (w : ℝ) ^ 2)
    (hw2 : 2592 * (w : ℝ) ^ 2 ≤ ε ^ 4 * L ^ 2) :
    ε ^ 2 * L ^ 2 / 648 * sumSq a ≤
      ∑ k ∈ range L, (∑ j ∈ Ico a (a + w), extra L j k) ^ 2 := by
  have hL' : (0 : ℝ) < L := by
    by_contra h
    have : (L : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg L)
    rw [this] at hL
    norm_num at hL
  have hε1 : ε < 1 := by
    have h : (0 : ℝ) < (1 - ε) * L := lt_of_lt_of_le (by
      exact_mod_cast (by omega : 0 < a + w)) hbL
    linarith [pos_of_mul_pos_left h hL'.le]
  have hw0 : (0 : ℝ) < (w : ℝ) ^ 2 := by
    have : 0 < ε ^ 2 * (w : ℝ) ^ 2 := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  have hw0' : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · norm_num at hw0
    · exact h
  have hbL' : a + w < L := by
    have : ((a + w : ℕ) : ℝ) < L := lt_of_le_of_lt hbL (by nlinarith [mul_pos hε hL'])
    exact_mod_cast this
  have haL' : (a : ℝ) ≤ L := by exact_mod_cast (by omega : a ≤ L)
  have hS := sumSq_nonneg a
  have hw6 : 6 * (a : ℝ) ≤ (w : ℝ) ^ 2 := by
    have h1 : ε ^ 2 * (w : ℝ) ^ 2 ≤ 1 * (w : ℝ) ^ 2 := by
      gcongr
      exact pow_le_one₀ hε.le hε1.le
    linarith
  set s := {k ∈ range (a + 1) | dev a k ≤ w / 3} with hs
  have h1 : ∑ k ∈ s, ((2 / 3 * ((a : ℝ) - k) * occ a k) ^ 2 / 2 -
      2 * (2 / 3 * (((a + w : ℕ) : ℝ) - k) * occ (a + w) k) ^ 2 -
      2 * (9 / (4 * ε ^ 2)) * (∑ j ∈ Ico a (a + w), siteProb j k) ^ 2) ≤
      ∑ k ∈ range L, (∑ j ∈ Ico a (a + w), extra L j k) ^ 2 := by
    refine (sum_le_sum fun k hk ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      fun _ _ _ ↦ sq_nonneg _)
    · have hk' := (mem_filter.1 hk).2
      have h2 : dev L k ≤ -(ε / 3 * L) := by
        rw [dev] at hk' ⊢
        push_cast at hbL
        have : 0 ≤ ε * L := by positivity
        have : (0 : ℝ) ≤ w := Nat.cast_nonneg w
        linarith
      have h3 := shift_sq_le (by positivity : 0 < ε / 3) hL h2
      have h4 : 1 / (4 * (ε / 3) ^ 2) = 9 / (4 * ε ^ 2) := by
        field_simp
        norm_num
      rw [h4] at h3
      rw [sum_Ico_extra]
      have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (∑ j ∈ Ico a (a + w), siteProb j k))
      generalize 2 / 3 * ((a : ℝ) - k) * occ a k = p
      generalize 2 / 3 * (((a + w : ℕ) : ℝ) - k) * occ (a + w) k = q
      have h6 : p ^ 2 / 2 - 2 * q ^ 2 -
          2 * (shift L k * ∑ j ∈ Ico a (a + w), siteProb j k) ^ 2 ≤
          (q - p - shift L k * ∑ j ∈ Ico a (a + w), siteProb j k) ^ 2 := by
        generalize shift L k * ∑ j ∈ Ico a (a + w), siteProb j k = r
        nlinarith [sq_nonneg (p - 2 * (q - r)), sq_nonneg (q + r)]
      rw [mul_pow] at h6
      linarith
    · have := mem_range.1 (mem_filter.1 hk).1
      exact mem_range.2 (by omega)
  refine le_trans ?_ h1
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, ← mul_sum]
  have h7 := sum_near_first_ge ha hw hw6
  have h8 := sum_near_last_le ha hw0' hbL'.le
  have h9 := sum_near_shift_le a w
  rw [← hs] at h7 h8 h9
  have h10 : (ε * L) ^ 2 ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) haL 2
  have h11 := mul_le_mul_of_nonneg_right h10 hS
  have h12 : (L : ℝ) ^ 3 / w ^ 2 ≤ ε ^ 2 * L ^ 2 / 3600 := by
    rw [div_le_div_iff₀ hw0 (by norm_num)]
    have := mul_le_mul_of_nonneg_right hw1 (sq_nonneg (L : ℝ))
    linarith
  have h13 := mul_le_mul_of_nonneg_right h12 hS
  have h14 : 2 * (9 / (4 * ε ^ 2)) *
      ∑ k ∈ s, (∑ j ∈ Ico a (a + w), siteProb j k) ^ 2 ≤ ε ^ 2 * L ^ 2 / 1296 * sumSq a := by
    calc _ ≤ 2 * (9 / (4 * ε ^ 2)) * (4 / 9 * w ^ 2 * sumSq a) := by gcongr
      _ = 2 / ε ^ 2 * w ^ 2 * sumSq a := by field_simp
      _ ≤ ε ^ 2 * L ^ 2 / 1296 * sumSq a := by
        gcongr
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  have h15 : 0 ≤ ε ^ 2 * (L : ℝ) ^ 2 * sumSq a := by positivity
  linarith

/-- For large `L`, the windows of about `60 √L / ε` sites satisfy the conditions of
`sum_window_extra_ge`. -/
theorem eventually_window {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop, ∀ w : ℕ,
    60 * √(L : ℝ) / ε ≤ w → (w : ℝ) ≤ 61 * √(L : ℝ) / ε →
      3600 * L ≤ ε ^ 2 * (w : ℝ) ^ 2 ∧ ε ^ 2 * (w : ℝ) ^ 2 ≤ 3721 * L ∧
        2592 * (w : ℝ) ^ 2 ≤ ε ^ 4 * L ^ 2 ∧ 2 * (w : ℝ) ≤ ε * L := by
  have hL : Tendsto (fun L : ℕ ↦ (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun L : ℕ ↦ √(L : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  filter_upwards [hL.eventually_ge_atTop (2592 * 3721 / ε ^ 6),
    hs.eventually_ge_atTop (122 / ε ^ 2)] with L h1 h2 w hw hw'
  have hsq : √(L : ℝ) ^ 2 = L := Real.sq_sqrt (Nat.cast_nonneg L)
  rw [div_le_iff₀ hε] at hw
  rw [le_div_iff₀ hε] at hw'
  have h3 : (60 * √(L : ℝ)) ^ 2 ≤ (w * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
  have h4 : (w * ε) ^ 2 ≤ (61 * √(L : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hw' 2
  rw [mul_pow, mul_pow, hsq] at h3 h4
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at h1
    refine le_of_mul_le_mul_left ?_ (pow_pos hε 2)
    calc ε ^ 2 * (2592 * (w : ℝ) ^ 2) ≤ 2592 * 3721 * L := by linarith
      _ ≤ L * ε ^ 6 * L := by gcongr
      _ = _ := by ring
  · rw [div_le_iff₀ (by positivity)] at h2
    refine le_of_mul_le_mul_right ?_ hε
    calc 2 * (w : ℝ) * ε ≤ 122 * √(L : ℝ) := by linarith
      _ ≤ √(L : ℝ) * ε ^ 2 * √(L : ℝ) := by gcongr
      _ = ε * L * ε := by linear_combination ε ^ 2 * hsq

/-- The `w` sites from the site `a` on. -/
def window (L a w : ℕ) : Finset (Fin L) := {j | (j : ℕ) ∈ Ico a (a + w)}

/-- **The distance to the conjectured value in a window.** For every `ε > 0` and every large `L`,
for all `t` and `J_z` and every window of `w` sites from `a` on, with `60 √L / ε ≤ w ≤ 61 √L / ε`,
between `ε L` and `(1 - ε) L`, the sum of `(A_ij - C_ij)²` over all `i` and over the `j` in the
window is at least a constant that depends only on `ε`. -/
theorem eventually_le_sum_window {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop,
    ∀ (t J : ℝ) (A : Fin L → Fin L → ℝ),
      (∀ i j, Tendsto (fun T ↦ timeMean t J T i j) atTop (𝓝 (A i j))) →
      ∀ a w : ℕ, 60 * √(L : ℝ) / ε ≤ w → (w : ℝ) ≤ 61 * √(L : ℝ) / ε → ε * L ≤ a →
        ((a + w : ℕ) : ℝ) ≤ (1 - ε) * L →
        ε ^ 6 / (2 * 10 ^ 9) ≤ ∑ j ∈ window L a w,
          ∑ i, (A i j - conjectured L i j) ^ 2 := by
  filter_upwards [eventually_large hε, eventually_window hε] with L hlarge hwin t J A hA a w
    hw hw' ha hb
  obtain ⟨h1, -, -, h4⟩ := hlarge
  obtain ⟨h5, h6, h7, h8⟩ := hwin w hw hw'
  have hL' : (0 : ℝ) < L := by
    by_contra h
    have : (L : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg L)
    rw [this] at h4
    norm_num at h4
  have ha12 : 12 ≤ a := by
    have : (12 : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hwa : 2 * w ≤ a := by
    have : 2 * (w : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hbL : a + w ≤ L := by
    have : ((a + w : ℕ) : ℝ) ≤ L := hb.trans (by nlinarith [mul_pos hε hL'])
    exact_mod_cast this
  let W : Finset (Fin L) := window L a w
  let v : Fin L → ℝ := fun j ↦ if (j : ℕ) ∈ Ico a (a + w) then 1 else 0
  have hsum (f : ℕ → ℝ) : ∑ j : Fin L, v j * f j = ∑ j ∈ Ico a (a + w), f j := by
    simp only [v, ite_mul, one_mul, zero_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ∈ Ico a (a + w) then f j else 0) L, ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have hcard : (#W : ℝ) = w := by
    have h := hsum fun _ ↦ 1
    simp only [mul_one, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, v] at h
    rw [← h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  have key := le_sum_timeAverage hA v
  have e (k : ℕ) : ∑ j : Fin L, v j * extra L j k = ∑ j ∈ Ico a (a + w), extra L j k :=
    hsum fun j ↦ extra L j k
  simp only [e] at key
  have hE := sum_window_extra_ge hε h1 ha12 hwa ha hb h5 h7
  have hW : ∑ i, ∑ j, v i * v j * (A i j - conjectured L i j) =
      ∑ p ∈ W ×ˢ W, (A p.1 p.2 - conjectured L p.1 p.2) := by
    rw [sum_product]
    simp only [W, window]
    rw [sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [v]
    split_ifs with h
    · rw [sum_filter]
      exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    · simp
  rw [hW] at key
  -- the size of the quadratic form
  have hQ : ε ^ 2 * √(L : ℝ) / 720 ≤
      ∑ p ∈ W ×ˢ W, (A p.1 p.2 - conjectured L p.1 p.2) := by
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hE (by positivity)) key)
    have h9 := le_sqrt_mul_sum_sq (show 1 ≤ a by omega)
    have h10 : √(a : ℝ) ≤ √L := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : a ≤ L))
    have hS := sumSq_nonneg a
    have h11 : 5 * √(a : ℝ) * sumSq a ≤ 5 * √(L : ℝ) * sumSq a := by gcongr
    have hsq : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt (Nat.cast_nonneg L)
    have h12 : √(L : ℝ) ≤ 5 * L * sumSq a := by
      have := mul_le_mul_of_nonneg_left (h9.trans h11) (Real.sqrt_nonneg (L : ℝ))
      calc √(L : ℝ) = √(L : ℝ) * 1 := (mul_one _).symm
        _ ≤ _ := this
        _ = _ := by linear_combination 5 * sumSq a * hsq
    calc ε ^ 2 * √(L : ℝ) / 720 ≤ ε ^ 2 * (5 * L * sumSq a) / 720 := by gcongr
      _ = _ := by field_simp; ring
  -- the inequality of Cauchy and Schwarz
  have hCS := sq_sum_le_card_mul_sum_sq (s := W ×ˢ W)
    (f := fun p ↦ A p.1 p.2 - conjectured L p.1 p.2)
  have hr : ∑ p ∈ W ×ˢ W, (A p.1 p.2 - conjectured L p.1 p.2) ^ 2 =
      ∑ j ∈ W, ∑ i ∈ W, (A i j - conjectured L i j) ^ 2 := sum_product_right _ _ _
  rw [card_product, Nat.cast_mul, hcard, hr] at hCS
  have hle : ∑ j ∈ W, ∑ i ∈ W, (A i j - conjectured L i j) ^ 2 ≤
      ∑ j ∈ W, ∑ i, (A i j - conjectured L i j) ^ 2 :=
    sum_le_sum fun j _ ↦ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hQ2 : (ε ^ 2 * √(L : ℝ) / 720) ^ 2 ≤
      (∑ p ∈ W ×ˢ W, (A p.1 p.2 - conjectured L p.1 p.2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hQ 2
  have h13 : (ε ^ 2 * √(L : ℝ) / 720) ^ 2 = ε ^ 4 * L / 518400 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
    ring
  rw [h13] at hQ2
  set R := ∑ j ∈ W, ∑ i, (A i j - conjectured L i j) ^ 2
  have hR : 0 ≤ R := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have h14 : ε ^ 4 * L / 518400 ≤ (w : ℝ) * w * R :=
    (hQ2.trans hCS).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have h15 := mul_le_mul_of_nonneg_left h14 (sq_nonneg ε)
  have h16 := mul_le_mul_of_nonneg_right h6 hR
  change ε ^ 6 / (2 * 10 ^ 9) ≤ R
  refine le_of_mul_le_mul_left ?_ hL'
  have h17 : 0 ≤ ε ^ 6 * (L : ℝ) := by positivity
  linarith

/-- **The rate `1 / L` fails.** In each window of `eventually_le_sum_window` there is a site `j`
with `Σ_i (A_ij - C_ij)² ≥ c / √L`, where `c > 0` depends only on `ε`. -/
theorem eventually_exists_le_row {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop,
    ∀ (t J : ℝ) (A : Fin L → Fin L → ℝ),
      (∀ i j, Tendsto (fun T ↦ timeMean t J T i j) atTop (𝓝 (A i j))) →
      ∀ a w : ℕ, 60 * √(L : ℝ) / ε ≤ w → (w : ℝ) ≤ 61 * √(L : ℝ) / ε → ε * L ≤ a →
        ((a + w : ℕ) : ℝ) ≤ (1 - ε) * L →
        ∃ j ∈ window L a w,
          ε ^ 7 / (122 * 10 ^ 9) / √(L : ℝ) ≤ ∑ i, (A i j - conjectured L i j) ^ 2 := by
  filter_upwards [eventually_le_sum_window hε, eventually_gt_atTop 0] with L h hL t J A hA
    a w hw hw' ha hb
  have h1 := h t J A hA a w hw hw' ha hb
  have hs : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  by_contra! hno
  set W : Finset (Fin L) := window L a w
  have hne : W.Nonempty := by
    refine ne_empty_iff_nonempty.1 ?_
    intro h0
    rw [h0, sum_empty] at h1
    have : 0 < ε ^ 6 / (2 * 10 ^ 9) := by positivity
    linarith
  have hcard : (#W : ℝ) ≤ w := by
    have h2 : #W ≤ #(Ico a (a + w)) := card_le_card_of_injOn (fun j ↦ (j : ℕ))
      (fun j hj ↦ (mem_filter.1 hj).2) fun i _ j _ hij ↦ Fin.ext hij
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h2
    exact_mod_cast h2
  have h3 : ∑ j ∈ W, ∑ i, (A i j - conjectured L i j) ^ 2 <
      #W * (ε ^ 7 / (122 * 10 ^ 9) / √(L : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hne fun j hj ↦ hno j hj
  have h4 : (#W : ℝ) * (ε ^ 7 / (122 * 10 ^ 9) / √(L : ℝ)) ≤ ε ^ 6 / (2 * 10 ^ 9) := by
    calc (#W : ℝ) * (ε ^ 7 / (122 * 10 ^ 9) / √(L : ℝ)) ≤
          61 * √(L : ℝ) / ε * (ε ^ 7 / (122 * 10 ^ 9) / √(L : ℝ)) := by
          gcongr
          exact hcard.trans hw'
      _ = _ := by field_simp; ring
  linarith

end LGT.TJz

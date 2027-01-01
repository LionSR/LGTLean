/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Chebyshev

/-!
# Estimates for the binomial distribution with the density `2 / 3`

At infinite temperature the sites of the `t-J_z` chain are occupied independently with the
probability `2 / 3`, so that the number of fermions on `j` sites has the distribution
`occ j k = binom j k 2^k / 3^j`. With `u = k - 2 j / 3` and `J = 2 j / 3` this file proves, without
Stirling's formula:

* `sum_sq_identity`: `Σ_k occ(j, k)² (J² - 6 J u² - 4 J u + 3 u³ + 4 u²) = 0`;
* `sum_sq_mul_dev_ge`, `sum_sq_mul_dev_le`: `Σ_k occ(j, k)² u²` lies between two multiples of
  `J Σ_k occ(j, k)²`;
* `le_sqrt_mul_sum_sq`: `Σ_k occ(j, k)²` is at least `1 / (5 √j)`;
* `sumSq_antitone`: this sum decreases with `j`.
-/

open Finset

namespace LGT.TJz

/-- The probability of `k` fermions on `j` sites at infinite temperature. -/
noncomputable def occ (j k : ℕ) : ℝ := j.choose k * 2 ^ k / 3 ^ j

/-- The deviation of the number `k` of fermions on `j` sites from its mean. -/
noncomputable def dev (j k : ℕ) : ℝ := k - 2 / 3 * j

theorem occ_nonneg (j k : ℕ) : 0 ≤ occ j k := by unfold occ; positivity

theorem occ_eq_zero {j k : ℕ} (h : j < k) : occ j k = 0 := by
  simp [occ, Nat.choose_eq_zero_of_lt h]

theorem occ_zero_zero : occ 0 0 = 1 := by simp [occ]

theorem occ_succ_succ (j k : ℕ) :
    occ (j + 1) (k + 1) = 2 / 3 * occ j k + 1 / 3 * occ j (k + 1) := by
  simp only [occ, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  field_simp

theorem occ_succ_zero (j : ℕ) : occ (j + 1) 0 = 1 / 3 * occ j 0 := by
  simp only [occ, Nat.choose_zero_right, pow_succ]
  field_simp

theorem succ_mul_occ (j k : ℕ) : ((k : ℝ) + 1) * occ j (k + 1) = 2 * (j - k) * occ j k := by
  rcases le_or_gt k j with h | h
  · have h1 : (j.choose (k + 1) : ℝ) * (k + 1) = j.choose k * (j - k) := by
      have := Nat.choose_succ_right_eq j k
      rw [← Nat.cast_sub h]
      exact_mod_cast this
    simp only [occ, pow_succ]
    field_simp
    linear_combination h1
  · rw [occ_eq_zero h, occ_eq_zero (by omega)]
    simp

/-- `(j + 1 - k) occ(j + 1, k) = (j + 1) / 3 occ(j, k)`. -/
theorem sub_mul_occ_succ (j k : ℕ) :
    ((j : ℝ) + 1 - k) * occ (j + 1) k = (j + 1) / 3 * occ j k := by
  cases k with
  | zero => rw [occ_succ_zero]; push_cast; ring
  | succ k =>
    rw [occ_succ_succ]
    have h := succ_mul_occ j k
    push_cast
    linear_combination (-1 / 3 : ℝ) * h

/-- The sums over the last site before a block of sites telescope. -/
theorem telescope (j k : ℕ) :
    2 / 3 * ((j + 1 : ℕ) - k : ℝ) * occ (j + 1) k - 2 / 3 * ((j : ℝ) - k) * occ j k =
      2 / 3 * occ j k * (dev j k + 1 / 3) := by
  have h := sub_mul_occ_succ j k
  rw [dev]
  push_cast
  linear_combination (2 / 3 : ℝ) * h

theorem sum_range_occ_mul (j : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (j + 2), occ (j + 1) k * f k =
      ∑ k ∈ range (j + 1), occ j k * (2 / 3 * f (k + 1) + 1 / 3 * f k) := by
  have h1 : ∑ k ∈ range (j + 1), occ j (k + 1) * f (k + 1) + occ j 0 * f 0 =
      ∑ k ∈ range (j + 1), occ j k * f k := by
    rw [← sum_range_succ' (fun k ↦ occ j k * f k), sum_range_succ,
      occ_eq_zero (by omega : j < j + 1)]
    ring
  rw [sum_range_succ', occ_succ_zero]
  have h2 : ∑ k ∈ range (j + 1), occ (j + 1) (k + 1) * f (k + 1) =
      2 / 3 * ∑ k ∈ range (j + 1), occ j k * f (k + 1) +
        1 / 3 * ∑ k ∈ range (j + 1), occ j (k + 1) * f (k + 1) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [occ_succ_succ]; ring
  have h3 : ∑ k ∈ range (j + 1), occ j k * (2 / 3 * f (k + 1) + 1 / 3 * f k) =
      2 / 3 * ∑ k ∈ range (j + 1), occ j k * f (k + 1) +
        1 / 3 * ∑ k ∈ range (j + 1), occ j k * f k := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h2, h3, ← h1]
  ring

theorem sum_occ (j : ℕ) : ∑ k ∈ range (j + 1), occ j k = 1 := by
  induction j with
  | zero => simp [occ_zero_zero]
  | succ j ih =>
    have h := sum_range_occ_mul j fun _ ↦ 1
    simp only [mul_one] at h
    rw [h]
    refine Eq.trans (sum_congr rfl fun k _ ↦ ?_) ih
    ring

theorem sum_occ_mul_dev (j : ℕ) : ∑ k ∈ range (j + 1), occ j k * dev j k = 0 := by
  induction j with
  | zero => simp [dev]
  | succ j ih =>
    rw [sum_range_occ_mul, ← ih]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [dev]
    push_cast
    ring

theorem sum_occ_mul_dev_sq (j : ℕ) :
    ∑ k ∈ range (j + 1), occ j k * dev j k ^ 2 = 2 / 9 * j := by
  induction j with
  | zero => simp [dev]
  | succ j ih =>
    rw [sum_range_occ_mul]
    have e : ∑ k ∈ range (j + 1), occ j k * (2 / 3 * dev (j + 1) (k + 1) ^ 2 +
        1 / 3 * dev (j + 1) k ^ 2) =
        ∑ k ∈ range (j + 1), occ j k * dev j k ^ 2 + 2 / 9 * ∑ k ∈ range (j + 1), occ j k := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [dev]
      push_cast
      ring
    rw [e, ih, sum_occ]
    push_cast
    ring

/-- The probability of a deviation of at least `d`. -/
theorem sum_occ_far_le (j : ℕ) {d : ℝ} (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k ≤ j ∧ d ≤ |dev j k|) : ∑ k ∈ s, occ j k ≤ 2 / 9 * j / d ^ 2 := by
  rw [le_div_iff₀ (by positivity), sum_mul, ← sum_occ_mul_dev_sq]
  calc ∑ k ∈ s, occ j k * d ^ 2 ≤ ∑ k ∈ s, occ j k * dev j k ^ 2 := by
        refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (occ_nonneg j k)
        rw [← sq_abs (dev j k)]
        exact pow_le_pow_left₀ hd.le (hs k hk).2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ mem_range.2 (Nat.lt_succ_of_le (hs k hk).1))
        fun k _ _ ↦ mul_nonneg (occ_nonneg j k) (sq_nonneg _)

/-! ### The sum of the squares -/

/-- The sum of the squares of the probabilities. -/
noncomputable def sumSq (j : ℕ) : ℝ := ∑ k ∈ range (j + 1), occ j k ^ 2

theorem sumSq_nonneg (j : ℕ) : 0 ≤ sumSq j := sum_nonneg fun _ _ ↦ sq_nonneg _

/-- An exact relation between the moments of the squares of the probabilities. -/
theorem sum_sq_identity (j : ℕ) :
    ∑ k ∈ range (j + 1), occ j k ^ 2 * ((2 / 3 * j) ^ 2 - 6 * (2 / 3 * j) * dev j k ^ 2 -
      4 * (2 / 3 * j) * dev j k + 3 * dev j k ^ 3 + 4 * dev j k ^ 2) = 0 := by
  let F : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 * occ j k ^ 2 * dev j k
  have h1 : ∑ k ∈ range (j + 1), (F (k + 1) - F k) = 0 := by
    rw [sum_range_sub]
    simp [F, occ_eq_zero (Nat.lt_succ_self j)]
  rw [← h1]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := succ_mul_occ j k
  have h2 : F (k + 1) = (2 * (j - k) * occ j k) ^ 2 * dev j (k + 1) := by
    simp only [F]
    rw [← h]
    push_cast
    ring
  rw [h2]
  simp only [F, dev]
  push_cast
  ring

theorem neg_le_dev (j k : ℕ) : -(2 / 3 * (j : ℝ)) ≤ dev j k := by
  rw [dev]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem dev_le {j k : ℕ} (h : k ≤ j) : dev j k ≤ 1 / 3 * j := by
  rw [dev]
  have : (k : ℝ) ≤ j := by exact_mod_cast h
  linarith

theorem sum_sq_mul_dev_ge (j : ℕ) :
    (2 / 3 * j - 4) * sumSq j ≤ 10 * ∑ k ∈ range (j + 1), occ j k ^ 2 * dev j k ^ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [sumSq, occ_zero_zero, dev]
  have hJ : (0 : ℝ) < 2 / 3 * j := by positivity
  refine le_of_mul_le_mul_left ?_ hJ
  rw [sumSq, mul_sum, mul_sum, mul_sum, mul_sum, ← sub_nonneg, ← sum_sub_distrib]
  refine le_of_le_of_eq ?_ ((congrArg (_ + ·) (sum_sq_identity j)).trans (add_zero _))
  rw [← sum_add_distrib]
  refine sum_nonneg fun k _ ↦ ?_
  have h1 := neg_le_dev j k
  have h2 : 0 ≤ 3 * dev j k ^ 2 * (dev j k + 2 / 3 * j) :=
    mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ (2 / 3 * j : ℝ) * (dev j k - 2) ^ 2 := by positivity
  have h4 := mul_nonneg (sq_nonneg (occ j k)) (add_nonneg (add_nonneg h2 h3)
    (show 0 ≤ 4 * dev j k ^ 2 by positivity))
  linear_combination h4

theorem sum_sq_mul_dev_le {j : ℕ} (hj : 12 ≤ j) :
    3 * ∑ k ∈ range (j + 1), occ j k ^ 2 * dev j k ^ 2 ≤ (2 / 3 * j + 4) * sumSq j := by
  have hj' : (12 : ℝ) ≤ j := by exact_mod_cast hj
  have hJ : (0 : ℝ) < 2 / 3 * j := by positivity
  refine le_of_mul_le_mul_left ?_ hJ
  rw [sumSq, mul_sum, mul_sum, mul_sum, mul_sum, ← sub_nonneg, ← sum_sub_distrib]
  refine le_of_le_of_eq ?_ ((congrArg (_ - ·) (sum_sq_identity j)).trans (sub_zero _))
  rw [← sum_sub_distrib]
  refine sum_nonneg fun k hk ↦ ?_
  have h1 := dev_le (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have h2 : 0 ≤ dev j k ^ 2 * (2 * (2 / 3 * j) - 3 * dev j k - 4) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ (2 / 3 * j : ℝ) * (dev j k + 2) ^ 2 := by positivity
  have h4 := mul_nonneg (sq_nonneg (occ j k)) (add_nonneg h2 h3)
  linear_combination h4

theorem card_le_of_abs_dev_lt {j : ℕ} {d : ℝ} (hd : 0 ≤ d) (s : Finset ℕ)
    (hs : ∀ k ∈ s, |dev j k| < d) : (#s : ℝ) ≤ 2 * d + 1 := by
  have hsub : s ⊆ Icc ⌈2 / 3 * (j : ℝ) - d⌉₊ ⌊2 / 3 * (j : ℝ) + d⌋₊ := by
    intro k hk
    have h := abs_lt.1 (hs k hk)
    rw [dev] at h
    rw [mem_Icc]
    exact ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 := Nat.floor_le (show 0 ≤ 2 / 3 * (j : ℝ) + d by positivity)
  have h3 := Nat.le_ceil (2 / 3 * (j : ℝ) - d)
  rcases le_or_gt ⌈2 / 3 * (j : ℝ) - d⌉₊ (⌊2 / 3 * (j : ℝ) + d⌋₊ + 1) with h | h
  · have h4 : (#s : ℝ) ≤ ((⌊2 / 3 * (j : ℝ) + d⌋₊ + 1 - ⌈2 / 3 * (j : ℝ) - d⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_sub h] at h4
    push_cast at h4
    linarith
  · rw [Nat.sub_eq_zero_of_le h.le] at h1
    have : (#s : ℝ) = 0 := by exact_mod_cast Nat.le_zero.1 h1
    rw [this]
    positivity

/-- The sum of the squares is at least of the order `1 / √j`. -/
theorem le_sqrt_mul_sum_sq {j : ℕ} (hj : 1 ≤ j) : 1 ≤ 5 * √j * sumSq j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hs1 : 1 ≤ √(j : ℝ) := Real.one_le_sqrt.2 hj'
  have hsq : √(j : ℝ) ^ 2 = j := Real.sq_sqrt (by positivity)
  let s := {k ∈ range (j + 1) | |dev j k| < √(j : ℝ)}
  let s' := {k ∈ range (j + 1) | ¬|dev j k| < √(j : ℝ)}
  have h1 : ∑ k ∈ s, occ j k + ∑ k ∈ s', occ j k = 1 := by
    rw [sum_filter_add_sum_filter_not, sum_occ]
  have h2 : ∑ k ∈ s', occ j k ≤ 2 / 9 := by
    refine (sum_occ_far_le j (d := √(j : ℝ)) (by positivity) s' fun k hk ↦ ?_).trans ?_
    · obtain ⟨h, h'⟩ := mem_filter.1 hk
      exact ⟨Nat.lt_succ_iff.1 (mem_range.1 h), not_lt.1 h'⟩
    · rw [hsq, mul_div_cancel_right₀ _ (by positivity)]
  have h3 : (#s : ℝ) ≤ 2 * √(j : ℝ) + 1 :=
    card_le_of_abs_dev_lt (by positivity) s fun k hk ↦ (mem_filter.1 hk).2
  have h4 : (∑ k ∈ s, occ j k) ^ 2 ≤ #s * ∑ k ∈ s, occ j k ^ 2 := sq_sum_le_card_mul_sum_sq
  have h5 : ∑ k ∈ s, occ j k ^ 2 ≤ sumSq j :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have h6 : (7 / 9 : ℝ) ^ 2 ≤ (∑ k ∈ s, occ j k) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h7 : (#s : ℝ) * ∑ k ∈ s, occ j k ^ 2 ≤ 3 * √(j : ℝ) * sumSq j :=
    mul_le_mul (by linarith) h5 (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  norm_num at h6
  linarith

theorem sumSq_succ_le (j : ℕ) : sumSq (j + 1) ≤ sumSq j := by
  have h1 : ∑ k ∈ range (j + 1), occ j (k + 1) ^ 2 + occ j 0 ^ 2 = sumSq j := by
    rw [← sum_range_succ' (fun k ↦ occ j k ^ 2), sum_range_succ, occ_eq_zero (Nat.lt_succ_self j),
      sumSq]
    ring
  have h2 (k : ℕ) : occ (j + 1) (k + 1) ^ 2 ≤
      2 / 3 * occ j k ^ 2 + 1 / 3 * occ j (k + 1) ^ 2 := by
    rw [occ_succ_succ]
    linarith [sq_nonneg (occ j k - occ j (k + 1))]
  calc sumSq (j + 1) = ∑ k ∈ range (j + 1), occ (j + 1) (k + 1) ^ 2 + occ (j + 1) 0 ^ 2 := by
        rw [sumSq, sum_range_succ']
    _ ≤ ∑ k ∈ range (j + 1), (2 / 3 * occ j k ^ 2 + 1 / 3 * occ j (k + 1) ^ 2) +
        1 / 3 * occ j 0 ^ 2 := by
      refine add_le_add (sum_le_sum fun k _ ↦ h2 k) ?_
      rw [occ_succ_zero]
      linarith [sq_nonneg (occ j 0)]
    _ = sumSq j := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have h3 : ∑ k ∈ range (j + 1), occ j k ^ 2 = sumSq j := rfl
      linear_combination (2 / 3 : ℝ) * h3 + (1 / 3 : ℝ) * h1

theorem sumSq_antitone : Antitone sumSq := antitone_nat_of_succ_le sumSq_succ_le

end LGT.TJz

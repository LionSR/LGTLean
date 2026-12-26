/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A small change of a parameter removes one of two phases

Let `w ≥ 0` be weights on a finite set and `0 ≤ k ≤ N` a function, for example the number of the
ordered links of a configuration, with the mean `N/2`. Let the mean of `k (N - k)` be at most
`ε² N² / 2`, `ε ≤ 1/8`, so that `k / N` is mostly near zero or near one, for `w` and for the weights
`w λ^k`, `λ ≥ 1`. If `λ^N ≥ 16 / ε²`, then the mean of `k` for `w λ^k` is at least `(1 - 4 ε) N`
(`LGT.le_mean_of_shift`), and similarly at most `4 ε N` for `w λ^{-k}` (`LGT.mean_le_of_shift`). So
the mean jumps in a window of the width `1/N` of `log λ`.

Also Chebyshev's inequality for weights (`LGT.sum_mul_sum_le_of_monovary_weight`). This file
mentions no gauge theory; it belongs in QICLean.
-/

open Finset

namespace LGT

variable {Ω : Type*} [Fintype Ω] {w w' : Ω → ℝ} {k : Ω → ℝ} {N ε lam : ℝ}

/-- **Chebyshev's inequality** for functions that increase together, with weights. -/
theorem sum_mul_sum_le_of_monovary_weight (hw : ∀ ω, 0 ≤ w ω) {f h : Ω → ℝ} (hfh : Monovary f h) :
    (∑ ω, w ω * f ω) * ∑ ω, w ω * h ω ≤ (∑ ω, w ω) * ∑ ω, w ω * (f ω * h ω) := by
  have h1 : 0 ≤ ∑ ω, ∑ ω', w ω * w ω' * ((f ω - f ω') * (h ω - h ω')) := by
    refine sum_nonneg fun ω _ ↦ sum_nonneg fun ω' _ ↦ mul_nonneg (mul_nonneg (hw ω) (hw ω')) ?_
    rcases lt_trichotomy (h ω) (h ω') with h2 | h2 | h2
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hfh h2)) (sub_nonpos.2 h2.le)
    · rw [h2, sub_self, mul_zero]
    · exact mul_nonneg (sub_nonneg.2 (hfh h2)) (sub_nonneg.2 h2.le)
  have h2 : ∑ ω, ∑ ω', w ω * w ω' * ((f ω - f ω') * (h ω - h ω')) =
      2 * ((∑ ω, w ω) * ∑ ω, w ω * (f ω * h ω)) -
        2 * ((∑ ω, w ω * f ω) * ∑ ω, w ω * h ω) := by
    have e1 : ∀ ω ω', w ω * w ω' * ((f ω - f ω') * (h ω - h ω')) =
        w ω * (f ω * h ω) * w ω' + w ω * (w ω' * (f ω' * h ω')) -
          (w ω * f ω * (w ω' * h ω') + w ω * h ω * (w ω' * f ω')) := fun ω ω' ↦ by ring
    simp only [e1, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

/-- The three parts of the weights. -/
theorem phases_of_mean (hw : ∀ ω, 0 ≤ w ω) (hN : 0 < N) (hk0 : ∀ ω, 0 ≤ k ω) (hkN : ∀ ω, k ω ≤ N)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hmid : ∑ ω, w ω * (k ω * (N - k ω)) ≤ ε ^ 2 / 2 * N ^ 2 * ∑ ω, w ω) :
    (∑ ω with ε * N < k ω ∧ k ω < (1 - ε) * N, w ω) ≤ ε * ∑ ω, w ω := by
  have h1 : ε / 2 * N ^ 2 * (∑ ω with ε * N < k ω ∧ k ω < (1 - ε) * N, w ω) ≤
      ∑ ω, w ω * (k ω * (N - k ω)) := by
    rw [mul_sum]
    refine (sum_le_sum fun ω hω ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun ω _ _ ↦ mul_nonneg (hw ω) (mul_nonneg (hk0 ω) (sub_nonneg.2 (hkN ω))))
    obtain ⟨h2, h3⟩ := (mem_filter.1 hω).2
    have h4 : ε / 2 * N ^ 2 ≤ k ω * (N - k ω) := by
      have h5 : 0 < (k ω - ε * N) * ((1 - ε) * N - k ω) :=
        mul_pos (sub_pos.2 h2) (sub_pos.2 h3)
      nlinarith [mul_pos hε (mul_pos hN hN)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h4 (hw ω)
  have h2 := h1.trans hmid
  have h3 : 0 < ε / 2 * N ^ 2 := by positivity
  refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) h3
  ring

/-- **The shift removes the phase with small `k`.** -/
theorem le_mean_of_shift (hw : ∀ ω, 0 ≤ w ω) (hN : 0 < N) (hk0 : ∀ ω, 0 ≤ k ω)
    (hkN : ∀ ω, k ω ≤ N) (hε : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hmean : ∑ ω, w ω * k ω = N / 2 * ∑ ω, w ω)
    (hmid : ∑ ω, w ω * (k ω * (N - k ω)) ≤ ε ^ 2 / 2 * N ^ 2 * ∑ ω, w ω)
    (hlam : 1 ≤ lam) (hw' : ∀ ω, w' ω = w ω * lam ^ k ω)
    (hmid' : ∑ ω, w' ω * (k ω * (N - k ω)) ≤ ε ^ 2 / 2 * N ^ 2 * ∑ ω, w' ω)
    (hshift : 16 / ε ^ 2 ≤ lam ^ N) :
    (1 - 4 * ε) * N * ∑ ω, w' ω ≤ ∑ ω, w' ω * k ω := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hw0' : ∀ ω, 0 ≤ w' ω := fun ω ↦ by
    rw [hw']; exact mul_nonneg (hw ω) (Real.rpow_nonneg hlam0.le _)
  have h1 := phases_of_mean hw hN hk0 hkN hε hε1 hmid
  have h1' := phases_of_mean hw0' hN hk0 hkN hε hε1 hmid'
  -- the parts of a sum
  have hsplit : ∀ v : Ω → ℝ, ∑ ω, v ω = (∑ ω with k ω ≤ ε * N, v ω) +
      ((∑ ω with ε * N < k ω ∧ k ω < (1 - ε) * N, v ω) + ∑ ω with (1 - ε) * N ≤ k ω, v ω) :=
    fun v ↦ by
      simp only [sum_filter]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun ω _ ↦ ?_
      have h2 : ε * N < (1 - ε) * N := by nlinarith
      by_cases h3 : k ω ≤ ε * N
      · simp [h3, not_lt.2 h3, not_le.2 (h3.trans_lt h2)]
      · by_cases h4 : (1 - ε) * N ≤ k ω
        · simp [h3, not_lt.2 h4, h4]
        · simp [h3, not_le.1 h3, not_le.1 h4, h4]
  set Z := ∑ ω, w ω with hZ
  set Z' := ∑ ω, w' ω with hZ'
  have hZ0 : 0 ≤ Z := sum_nonneg fun ω _ ↦ hw ω
  have hZ0' : 0 ≤ Z' := sum_nonneg fun ω _ ↦ hw0' ω
  -- the weight of the ordered phase before the shift
  have h2 : Z / 4 ≤ ∑ ω with (1 - ε) * N ≤ k ω, w ω := by
    have h3 := hsplit fun ω ↦ w ω * k ω
    have a1 : ∑ ω with k ω ≤ ε * N, w ω * k ω ≤ ε * N * Z := by
      rw [hZ, mul_sum]
      refine (sum_le_sum fun ω hω ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun ω _ _ ↦ mul_nonneg (by positivity) (hw ω))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (mem_filter.1 hω).2 (hw ω)
    have a2 : ∀ p : Ω → Prop, ∀ [DecidablePred p], ∑ ω with p ω, w ω * k ω ≤
        N * ∑ ω with p ω, w ω := fun p _ ↦ by
      rw [mul_sum]
      refine sum_le_sum fun ω _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hkN ω) (hw ω)
    have h4 := a2 fun ω ↦ ε * N < k ω ∧ k ω < (1 - ε) * N
    have h5 := a2 fun ω ↦ (1 - ε) * N ≤ k ω
    rw [hmean] at h3
    have h6 : N * (Z / 4) ≤ N * ∑ ω with (1 - ε) * N ≤ k ω, w ω := by
      have h7 := mul_le_mul_of_nonneg_left h1 hN.le
      have h8 : ε * (N * Z) ≤ 1 / 8 * (N * Z) :=
        mul_le_mul_of_nonneg_right hε1 (mul_nonneg hN.le hZ0)
      nlinarith
    exact le_of_mul_le_mul_left h6 hN
  -- the two phases after the shift
  set P := ∑ ω with (1 - ε) * N ≤ k ω, w' ω with hP
  have h3 : lam ^ ((1 - ε) * N) * (Z / 4) ≤ P := by
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hlam0.le _)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun ω hω ↦ ?_
    rw [hw', mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlam (mem_filter.1 hω).2)
      (hw ω)
  have h4 : ∑ ω with k ω ≤ ε * N, w' ω ≤ lam ^ (ε * N) * Z := by
    rw [hZ, mul_sum]
    refine (sum_le_sum fun ω hω ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun ω _ _ ↦ mul_nonneg (Real.rpow_nonneg hlam0.le _) (hw ω))
    rw [hw', mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hlam (mem_filter.1 hω).2)
      (hw ω)
  have h5 : 4 / ε ≤ lam ^ (N / 2) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Real.rpow_nonneg hlam0.le _) ?_
    rw [← Real.rpow_natCast (lam ^ (N / 2)), ← Real.rpow_mul hlam0.le]
    convert hshift using 1
    · rw [div_pow]; norm_num
    · congr 1; push_cast; ring
  have h6 : ∑ ω with k ω ≤ ε * N, w' ω ≤ ε * P := by
    have h7 : 4 / ε * lam ^ (ε * N) ≤ lam ^ ((1 - ε) * N) := by
      calc _ ≤ lam ^ (N / 2) * lam ^ (ε * N) :=
            mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hlam0.le _)
        _ = lam ^ (N / 2 + ε * N) := (Real.rpow_add hlam0 _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlam (by nlinarith)
    calc _ ≤ lam ^ (ε * N) * Z := h4
      _ = ε * (4 / ε * lam ^ (ε * N) * (Z / 4)) := by field_simp
      _ ≤ ε * (lam ^ ((1 - ε) * N) * (Z / 4)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h7 (by linarith)) hε.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hε.le
  have h7 := hsplit w'
  have hPZ : P ≤ Z' := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ ↦ hw0' ω
  have h8 : (1 - 2 * ε) * Z' ≤ P := by
    have h9 : ε * P ≤ ε * Z' := mul_le_mul_of_nonneg_left hPZ hε.le
    linarith
  calc _ ≤ (1 - ε) * N * ((1 - 2 * ε) * Z') := by
        have : 0 ≤ N * Z' := mul_nonneg hN.le hZ0'
        nlinarith [mul_nonneg hε.le this, mul_nonneg (mul_nonneg hε.le hε.le) this]
    _ ≤ (1 - ε) * N * P := mul_le_mul_of_nonneg_left h8 (by nlinarith)
    _ ≤ ∑ ω with (1 - ε) * N ≤ k ω, w' ω * k ω := by
        rw [hP, mul_sum]
        refine sum_le_sum fun ω hω ↦ ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (mem_filter.1 hω).2 (hw0' ω)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun ω _ _ ↦ mul_nonneg (hw0' ω) (hk0 ω)

/-- **The shift in the other direction** removes the phase with large `k`. -/
theorem mean_le_of_shift (hw : ∀ ω, 0 ≤ w ω) (hN : 0 < N) (hk0 : ∀ ω, 0 ≤ k ω)
    (hkN : ∀ ω, k ω ≤ N) (hε : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hmean : ∑ ω, w ω * k ω = N / 2 * ∑ ω, w ω)
    (hmid : ∑ ω, w ω * (k ω * (N - k ω)) ≤ ε ^ 2 / 2 * N ^ 2 * ∑ ω, w ω)
    (hlam : 1 ≤ lam) (hw' : ∀ ω, w ω = w' ω * lam ^ k ω)
    (hmid' : ∑ ω, w' ω * (k ω * (N - k ω)) ≤ ε ^ 2 / 2 * N ^ 2 * ∑ ω, w' ω)
    (hshift : 16 / ε ^ 2 ≤ lam ^ N) :
    ∑ ω, w' ω * k ω ≤ 4 * ε * N * ∑ ω, w' ω := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hlN : 0 < lam ^ N := Real.rpow_pos_of_pos hlam0 _
  -- the numbers `N - k`
  have e1 : ∀ v : Ω → ℝ, ∑ ω, v ω * (N - k ω) = N * ∑ ω, v ω - ∑ ω, v ω * k ω := fun v ↦ by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ ↦ by ring
  have e2 : ∀ v : Ω → ℝ, ∑ ω, v ω * ((N - k ω) * (N - (N - k ω))) =
      ∑ ω, v ω * (k ω * (N - k ω)) := fun v ↦ sum_congr rfl fun ω _ ↦ by ring
  have e3 : ∀ f : Ω → ℝ, ∑ ω, lam ^ N * w' ω * f ω = lam ^ N * ∑ ω, w' ω * f ω := fun f ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ ↦ by ring
  have e4 : ∑ ω, lam ^ N * w' ω = lam ^ N * ∑ ω, w' ω := (mul_sum _ _ _).symm
  have h := le_mean_of_shift (k := fun ω ↦ N - k ω) (w' := fun ω ↦ lam ^ N * w' ω) hw hN
    (fun ω ↦ sub_nonneg.2 (hkN ω)) (fun ω ↦ by linarith [hk0 ω]) hε hε1
    (by rw [e1, hmean]; ring) (by rw [e2]; exact hmid) hlam (fun ω ↦ by
      rw [hw' ω, mul_assoc, ← Real.rpow_add hlam0, add_sub_cancel, mul_comm])
    (by
      rw [e3, e4, e2]
      calc _ ≤ lam ^ N * (ε ^ 2 / 2 * N ^ 2 * ∑ ω, w' ω) := mul_le_mul_of_nonneg_left hmid' hlN.le
        _ = _ := by ring) hshift
  rw [e3, e4, e1] at h
  have h2 : lam ^ N * ((1 - 4 * ε) * N * ∑ ω, w' ω) ≤
      lam ^ N * (N * ∑ ω, w' ω - ∑ ω, w' ω * k ω) := by linarith
  have h3 := le_of_mul_le_mul_left h2 hlN
  linarith

end LGT

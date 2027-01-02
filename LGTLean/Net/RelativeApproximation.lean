/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PositiveExpansion

/-!
# Omission, rounding, and squared fidelity

The two sources of error can be budgeted separately even if
the summands are far from orthogonal. All statements are invariant
under common rescaling of the target and its approximation.

Move this estimate to QICLean after testing the interface on the
vertex and its truncations.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {x y : V} {δ ε : ℝ}

/-- Relative squared error before normalizing. -/
def RelativeApproximation (x y : V) (ε : ℝ) := ‖y - x‖ ^ 2 ≤ ε * ‖x‖ ^ 2

namespace RelativeApproximation

variable (h : RelativeApproximation x y ε)

include h

omit [InnerProductSpace ℂ V] in
theorem ne_zero (hx : x ≠ 0) (he : ε < 1) : y ≠ 0 := by
  rintro rfl
  simp only [RelativeApproximation, zero_sub, norm_neg] at h
  exact (mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.mpr hx) 2) he).not_ge h

omit [InnerProductSpace ℂ V] in
theorem mono (he : ε ≤ δ) : RelativeApproximation x y δ :=
  h.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

theorem overlap : (1 - ε) * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 := by
  unfold RelativeApproximation at h
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex] at h
  have he := mul_le_mul_of_nonneg_right h (sq_nonneg ‖y‖)
  have hh := mul_le_mul_of_nonneg_right (Complex.re_le_norm ⟪y, x⟫_ℂ) (sq_nonneg ‖y‖)
  linarith only [he, hh, sq_nonneg (‖⟪y, x⟫_ℂ‖ - ‖y‖ ^ 2)]

/-- Fidelity of the two rays. -/
theorem fidelity (hx : x ≠ 0) (he : ε < 1) :
    1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr (h.ne_zero hx he)
  rw [le_div_iff₀ (by positivity), ← mul_assoc]
  exact h.overlap

omit h in
/-- Invariance of the conclusion if only the proof knows the right scale. -/
theorem ray {a : ℂ} (ha : RelativeApproximation x (a • y) ε) (hx : x ≠ 0) (he : ε < 1) :
    y ≠ 0 ∧ 1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hn := ha.ne_zero hx he
  have h₁ : a ≠ 0 := by rintro rfl; exact hn (zero_smul _ _)
  have h₂ : y ≠ 0 := by rintro rfl; exact hn (smul_zero _)
  refine ⟨h₂, ?_⟩
  have hp := ha.fidelity hx he
  rw [inner_smul_left, norm_mul, Complex.norm_conj, norm_smul, mul_pow, mul_pow,
    mul_left_comm (‖x‖ ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h₁))] at hp
  exact hp

end RelativeApproximation

namespace PositiveExpansion

variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] {v : I → V} {w : I → ℝ}
  (h : PositiveExpansion x v w)

include h

/-- Separate the error in retained summands from omitted weight. -/
theorem approximate_weighted (S : Finset I) (u : I → ℂ)
    (hr : ∑ i ∈ S, ‖u i - 1‖ ^ 2 * w i ≤ δ * ∑ i, w i)
    (ht : ∑ i ∈ Sᶜ, w i ≤ ε * ∑ i, w i) :
    RelativeApproximation x (∑ i ∈ S, u i • v i) (ε + δ) := by
  classical
  let z := fun i ↦ if i ∈ S then u i else 0
  have hz : ∑ i, z i • v i = ∑ i ∈ S, u i • v i := by
    rw [← sum_filter_of_ne (s := univ) (p := fun i ↦ i ∈ S) (by
      intro i _ hi
      by_contra hn
      simp [z, hn] at hi)]
    rw [filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun i hi ↦ by simp [z, hi]
  rw [← hz]
  apply h.error
  rw [← sum_add_sum_compl S, add_mul, add_comm (ε * _)]
  refine add_le_add (le_trans ?_ hr) (le_trans ?_ ht)
  · exact sum_le_sum fun i hi ↦ by simp [z, hi]
  · exact sum_le_sum fun i hi ↦ by simp [z, mem_compl.mp hi]

/-- Keep a subset of the summands. An rms tolerance on retained
terms and a bound on omitted weight give a relative norm bound. -/
theorem approximate (S : Finset I) (u : I → ℂ)
    (hr : ∀ i ∈ S, ‖u i - 1‖ ≤ δ) (ht : ∑ i ∈ Sᶜ, w i ≤ ε * ∑ i, w i) :
    RelativeApproximation x (∑ i ∈ S, u i • v i) (ε + δ ^ 2) := by
  apply h.approximate_weighted S u _ ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_univ_sum_of_nonneg (s := S) (fun i ↦ (h.pos i).le)) (sq_nonneg δ))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hr i hi) 2) (h.pos i).le

theorem truncate (S : Finset I) (ht : ∑ i ∈ Sᶜ, w i ≤ ε * ∑ i, w i) :
    RelativeApproximation x (∑ i ∈ S, v i) ε := by
  simpa using h.approximate S (fun _ ↦ 1) (δ := 0) (by simp) ht

end PositiveExpansion

end ManyBody

end

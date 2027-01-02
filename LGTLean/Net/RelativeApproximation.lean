/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PositiveExpansion

/-!
# Approximating a sum of vectors by omitting and rounding summands

For vectors `x`, `y` of a complex inner product space, `ManyBody.RelativeApproximation x y ε` is the
inequality `‖y - x‖² ≤ ε ‖x‖²`. For `ε < 1` and `x ≠ 0` it implies `y ≠ 0` and, for the rays of `x`
and `y`, `|⟨y, x⟩|² / (‖x‖² ‖y‖²) ≥ 1 - ε`.

Let `x = ∑ i, v i` be a finite sum with `⟨v i, v j⟩ ≥ 0` and `Re ⟨v i, x⟩ = c w i` for weights
`w i > 0` and a constant `c` (`ManyBody.PositiveExpansion x v w`). Keep the summands in a set `S`
and replace `v i` by `u i v i` there. The relative squared error is at most the sum of two parts:
the fraction of the total weight `∑ i, w i` outside of `S`, and the weighted mean of `|u i - 1|²`.
The vectors `v i` need not be nearly orthogonal. Lower bounds for the error are in
`LGTLean/Net/ProjectionError.lean`.

## Main results

* `ManyBody.RelativeApproximation.fidelity`, `ManyBody.RelativeApproximation.ray`: the bound for
  rays.
* `ManyBody.PositiveExpansion.approximate_weighted`, `ManyBody.PositiveExpansion.approximate`,
  `ManyBody.PositiveExpansion.truncate`: the error of the approximation.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {x y : V} {δ ε : ℝ}

/-- `‖y - x‖² ≤ ε ‖x‖²`: the relative squared error of `y` as an approximation of `x` is at most
`ε`. -/
def RelativeApproximation (x y : V) (ε : ℝ) := ‖y - x‖ ^ 2 ≤ ε * ‖x‖ ^ 2

namespace RelativeApproximation

variable (h : RelativeApproximation x y ε)

include h

omit [InnerProductSpace ℂ V] in
/-- An approximation of a nonzero vector with a relative squared error below one is nonzero. -/
theorem ne_zero (hx : x ≠ 0) (he : ε < 1) : y ≠ 0 := by
  rintro rfl
  simp only [RelativeApproximation, zero_sub, norm_neg] at h
  exact (mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.mpr hx) 2) he).not_ge h

omit [InnerProductSpace ℂ V] in
theorem mono (he : ε ≤ δ) : RelativeApproximation x y δ :=
  h.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

/-- `(1 - ε) ‖x‖² ‖y‖² ≤ |⟨y, x⟩|²`. -/
theorem overlap : (1 - ε) * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 := by
  unfold RelativeApproximation at h
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex] at h
  have he := mul_le_mul_of_nonneg_right h (sq_nonneg ‖y‖)
  have hh := mul_le_mul_of_nonneg_right (Complex.re_le_norm ⟪y, x⟫_ℂ) (sq_nonneg ‖y‖)
  linarith only [he, hh, sq_nonneg (‖⟪y, x⟫_ℂ‖ - ‖y‖ ^ 2)]

/-- For `x ≠ 0` and `ε < 1`, `|⟨y, x⟩|² / (‖x‖² ‖y‖²) ≥ 1 - ε`. -/
theorem fidelity (hx : x ≠ 0) (he : ε < 1) :
    1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr (h.ne_zero hx he)
  rw [le_div_iff₀ (by positivity), ← mul_assoc]
  exact h.overlap

omit h in
/-- If some complex multiple `a y` approximates `x ≠ 0` with the relative squared error `ε < 1`,
then `y ≠ 0` and `|⟨y, x⟩|² / (‖x‖² ‖y‖²) ≥ 1 - ε`. -/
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

/-- If the summands outside `S` have at most the fraction `ε` of the total weight and
`∑ i ∈ S, |u i - 1|² w i ≤ δ ∑ i, w i`, then `∑ i ∈ S, u i v i` approximates `x` with the relative
squared error `ε + δ`. -/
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

/-- If the summands outside `S` have at most the fraction `ε` of the total weight and
`|u i - 1| ≤ δ` for all `i ∈ S`, then `∑ i ∈ S, u i v i` approximates `x` with the relative squared
error `ε + δ²`. -/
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

/-- If the summands outside `S` have at most the fraction `ε` of the total weight, then
`∑ i ∈ S, v i` approximates `x` with the relative squared error `ε`. -/
theorem truncate (S : Finset I) (ht : ∑ i ∈ Sᶜ, w i ≤ ε * ∑ i, w i) :
    RelativeApproximation x (∑ i ∈ S, v i) ε := by
  simpa using h.approximate S (fun _ ↦ 1) (δ := 0) (by simp) ht

end PositiveExpansion

end ManyBody

end

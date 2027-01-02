/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PositiveLower

/-!
# A lower bound for sparse approximation in projective space

The omitted proportion controls infidelity even if every
retained coefficient is reoptimized over the complex numbers.

Move these norm estimates to QICLean once the vertex application
has settled.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {x : V} {v : I → V} {w : I → ℝ} {ρ : ℝ}

/-- Use the orthogonal projection onto the approximating ray. -/
theorem infidelity_of_line {y : V} (hx : x ≠ 0) (hy : y ≠ 0) {ε : ℝ}
    (h : ∀ a : ℂ, ε * ‖x‖ ^ 2 ≤ ‖a • y - x‖ ^ 2) :
    ε ≤ 1 - ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hp := norm_pos_iff.mpr hx
  have hq := norm_pos_iff.mpr hy
  have he := h (⟪y, x⟫_ℂ / (↑(‖y‖ ^ 2 : ℝ) : ℂ))
  have hh : (starRingEnd ℂ (⟪y, x⟫_ℂ / (↑(‖y‖ ^ 2 : ℝ) : ℂ)) * ⟪y, x⟫_ℂ).re =
      ‖⟪y, x⟫_ℂ‖ ^ 2 / ‖y‖ ^ 2 := by
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_left, hh, norm_smul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at he
  field_simp at he ⊢
  linarith only [he]

namespace PositiveExpansion

variable [Nonempty I] [DecidableEq I] (h : PositiveExpansion x v w)

include h

theorem omit_error (hd : DiagonalShare x v ρ) (hρ : 1 ≤ 2 * ρ)
    (S : Finset I) {δ : ℝ} (ht : δ * ∑ i, w i ≤ ∑ i ∈ Sᶜ, w i) (u : I → ℂ) :
    (2 * ρ - 1) * δ * ‖x‖ ^ 2 ≤ ‖(∑ i ∈ S, u i • v i) - x‖ ^ 2 := by
  let z := fun i ↦ if i ∈ S then u i else 0
  have hz : ∑ i, z i • v i = ∑ i ∈ S, u i • v i := by
    rw [← sum_filter_of_ne (s := univ) (p := fun i ↦ i ∈ S) (by
      intro i _ hi
      by_contra hn
      simp [z, hn] at hi)]
    rw [filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun i hi ↦ by simp [z, hi]
  have hw : δ * ∑ i, w i ≤ ∑ i, ‖z i - 1‖ ^ 2 * w i := by
    refine ht.trans (le_trans ?_ (sum_le_univ_sum_of_nonneg (s := Sᶜ)
      (f := fun i ↦ ‖z i - 1‖ ^ 2 * w i) fun i ↦ mul_nonneg (sq_nonneg _) (h.pos i).le))
    exact sum_le_sum fun i hi ↦ by simp [z, mem_compl.mp hi]
  simpa only [sub_smul, one_smul, sum_sub_distrib, h.sum_eq, hz]
    using h.relative_lower hd hρ (fun i ↦ z i - 1) hw

theorem infidelity (hd : DiagonalShare x v ρ) (hρ : 1 ≤ 2 * ρ)
    (S : Finset I) {δ : ℝ} (ht : δ * ∑ i, w i ≤ ∑ i ∈ Sᶜ, w i) (hx : x ≠ 0)
    {y : V} (hy : y ≠ 0) (hu : ∃ u : I → ℂ, y = ∑ i ∈ S, u i • v i) :
    (2 * ρ - 1) * δ ≤ 1 - ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨u, rfl⟩ := hu
  apply infidelity_of_line hx hy
  intro a
  rw [smul_sum]
  simpa only [smul_smul] using h.omit_error hd hρ S ht (fun i ↦ a * u i)

end PositiveExpansion

end ManyBody

end

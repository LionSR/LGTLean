/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Controlling relative coefficient errors in a nonorthogonal sum

If all pairings of the summands are real and nonnegative, the
relative error in Hilbert space is bounded by the root mean square
of the individual relative errors with the row sums as weights.
No condition number enters this estimate.

Move this estimate to QICLean after testing the interface on the
vertex and its truncations.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

theorem re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A decomposition into summands with nonnegative pairings and
a given distribution of overlaps with the whole. -/
structure PositiveExpansion (x : V) (v : I → V) (w : I → ℝ) : Prop where
  sum_eq : ∑ i, v i = x
  pos : ∀ i, 0 < w i
  gram : ∀ i j, ∃ r : ℝ, 0 ≤ r ∧ ⟪v i, v j⟫_ℂ = r
  row : ∃ c : ℝ, ∀ i, (⟪v i, x⟫_ℂ).re = c * w i

namespace PositiveExpansion

variable {x : V} {v : I → V} {w : I → ℝ} (h : PositiveExpansion x v w)

include h

private theorem pair (u : I → ℂ) (i j : I) :
    2 * (⟪u i • v i, u j • v j⟫_ℂ).re ≤
      ‖u i‖ ^ 2 * (⟪v i, v j⟫_ℂ).re + ‖u j‖ ^ 2 * (⟪v j, v i⟫_ℂ).re := by
  obtain ⟨r, hr, he⟩ := h.gram i j
  rw [inner_smul_left, inner_smul_right, ← inner_conj_symm (v j) (v i), he, Complex.conj_ofReal,
    Complex.ofReal_re, ← mul_assoc _ (u j), Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.ofReal_re]
  have ht := Complex.re_le_norm (starRingEnd ℂ (u i) * u j)
  rw [norm_mul, Complex.norm_conj] at ht
  have hp := mul_le_mul_of_nonneg_right ht hr
  linarith only [hp, mul_nonneg (sq_nonneg (‖u i‖ - ‖u j‖)) hr]

theorem norm_sq_le (u : I → ℂ) :
    ‖∑ i, u i • v i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 * (⟪v i, x⟫_ℂ).re := by
  have hi := sum_le_sum (s := univ) fun i _ ↦
    sum_le_sum (s := univ) fun j _ ↦ h.pair u i j
  simp only [sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← inner_sum, ← sum_inner] at hi
  rw [sum_comm (f := fun i j ↦ ‖u j‖ ^ 2 * (⟪v j, v i⟫_ℂ).re)] at hi
  simp only [← mul_sum, ← Complex.re_sum, ← inner_sum, h.sum_eq] at hi
  have he (z : V) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  rw [he] at hi
  linarith only [hi]

/-- The comparison in relative form, for arbitrary complex multipliers. -/
theorem relative [Nonempty I] (u : I → ℂ) {ε : ℝ}
    (hu : ∑ i, ‖u i‖ ^ 2 * w i ≤ ε * ∑ i, w i) :
    ‖∑ i, u i • v i‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
  obtain ⟨c, hc⟩ := h.row
  have he : ‖x‖ ^ 2 = c * ∑ i, w i := by
    calc
      _ = (⟪∑ i, v i, x⟫_ℂ).re := by rw [h.sum_eq]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
      _ = _ := by rw [sum_inner, Complex.re_sum, mul_sum]; exact sum_congr rfl fun i _ ↦ hc i
  have hp : 0 ≤ c := nonneg_of_mul_nonneg_left (he ▸ sq_nonneg ‖x‖)
    (sum_pos (fun i _ ↦ h.pos i) univ_nonempty)
  apply (h.norm_sq_le u).trans
  calc
    _ = c * ∑ i, ‖u i‖ ^ 2 * w i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [hc, mul_left_comm]
    _ ≤ c * (ε * ∑ i, w i) := mul_le_mul_of_nonneg_left hu hp
    _ = _ := by rw [he, mul_left_comm]

theorem error [Nonempty I] (u : I → ℂ) {ε : ℝ}
    (hu : ∑ i, ‖u i - 1‖ ^ 2 * w i ≤ ε * ∑ i, w i) :
    ‖(∑ i, u i • v i) - x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
  simpa only [sub_smul, one_smul, sum_sub_distrib, h.sum_eq]
    using h.relative (fun i ↦ u i - 1) hu

end PositiveExpansion

end ManyBody

end

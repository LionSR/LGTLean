/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PositiveExpansion

/-!
# A lower bound for the norm of combinations of positively correlated vectors

Let `x = ∑ i, v i` be a finite sum of vectors in a complex inner product space such that all
`⟪v i, v j⟫` are real and nonnegative and `⟪v i, x⟫ = c w i` with weights `w i > 0` and one constant
`c` (`ManyBody.PositiveExpansion x v w`, from `LGTLean/Net/PositiveExpansion.lean`). Suppose in
addition that the diagonal term has at least the share `ρ` of each row of the Gram matrix,
`⟪v i, v i⟫ ≥ ρ ∑ j, ⟪v i, v j⟫`. Then for all complex coefficients `u`

`‖∑ i, u i • v i‖² ≥ (2 ρ - 1) ∑ i, |u i|² ⟪v i, x⟫`.

The proof is that of diagonal dominance: each off-diagonal term is at least
`-⟪v i, v j⟫ (|u i|² + |u j|²) / 2`. The bound has content for `ρ > 1/2`.

## Main definitions

* `ManyBody.DiagonalShare`: the lower bound on the diagonal terms.

## Main results

* `ManyBody.PositiveExpansion.norm_sq_ge`: the displayed bound.
* `ManyBody.PositiveExpansion.relative_lower`: the bound relative to `‖x‖²`.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {x : V} {v : I → V} {w : I → ℝ} {ρ : ℝ}

/-- The diagonal of the Gram matrix of `v` has at least the share `ρ` of each row:
`ρ Re ⟪v i, x⟫ ≤ Re ⟪v i, v i⟫` for all `i`, where in the applications `x = ∑ j, v j`. -/
def DiagonalShare (x : V) (v : I → V) (ρ : ℝ) : Prop :=
  ∀ i, ρ * (⟪v i, x⟫_ℂ).re ≤ (⟪v i, v i⟫_ℂ).re

namespace PositiveExpansion

variable (h : PositiveExpansion x v w)

private def balance [DecidableEq I] (v : I → V) (i j : I) :=
  (if i = j then (⟪v i, v i⟫_ℂ).re else 0) * 2 - (⟪v i, v j⟫_ℂ).re

include h

private theorem row_bound [DecidableEq I] (hd : DiagonalShare x v ρ) (i : I) :
    (2 * ρ - 1) * (⟪v i, x⟫_ℂ).re ≤ ∑ j, balance v i j := by
  simp only [balance, sum_sub_distrib, ← sum_mul, sum_ite_eq, mem_univ, ite_true,
    ← Complex.re_sum, ← inner_sum, h.sum_eq]
  linarith only [hd i]

private theorem lower_pair [DecidableEq I] (u : I → ℂ) (i j : I) :
    ‖u i‖ ^ 2 * balance v i j + ‖u j‖ ^ 2 * balance v j i ≤
      2 * (⟪u i • v i, u j • v j⟫_ℂ).re := by
  by_cases he : i = j
  · subst j
    simp only [balance, ite_true, re_inner_self, norm_smul, mul_pow]
    exact le_of_eq (by ring)
  obtain ⟨a, ha, hg⟩ := h.gram i j
  simp only [balance, ite_eq_right he, ite_eq_right (Ne.symm he)]
  rw [inner_smul_left, inner_smul_right, ← inner_conj_symm (v j) (v i), hg, Complex.conj_ofReal,
    ← mul_assoc _ (u j), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hu := Complex.re_le_norm (-(starRingEnd ℂ (u i) * u j))
  rw [norm_neg, norm_mul, Complex.norm_conj, Complex.neg_re] at hu
  linarith only [mul_le_mul_of_nonneg_right hu ha, mul_nonneg (sq_nonneg (‖u i‖ - ‖u j‖)) ha]

/-- If `x = ∑ i, v i` is a positive expansion with diagonal share `ρ`, then
`(2 ρ - 1) ∑ i, |u i|² Re ⟪v i, x⟫ ≤ ‖∑ i, u i • v i‖²` for all `u : I → ℂ`. -/
theorem norm_sq_ge (hd : DiagonalShare x v ρ) (u : I → ℂ) :
    (2 * ρ - 1) * ∑ i, ‖u i‖ ^ 2 * (⟪v i, x⟫_ℂ).re ≤ ‖∑ i, u i • v i‖ ^ 2 := by
  classical
  have hi := sum_le_sum (s := univ) fun i _ ↦
    sum_le_sum (s := univ) fun j _ ↦ h.lower_pair u i j
  simp only [sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← inner_sum, ← sum_inner] at hi
  rw [sum_comm (f := fun i j ↦ ‖u j‖ ^ 2 * balance v j i)] at hi
  simp only [← mul_sum, re_inner_self] at hi
  refine le_trans ?_ (show (∑ i, ‖u i‖ ^ 2 * ∑ j, balance v i j) ≤ _ by linarith only [hi])
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.row_bound hd i) (sq_nonneg _)

/-- If `x = ∑ i, v i` is a positive expansion with the weights `w` and diagonal share `ρ ≥ 1/2`, and
if `∑ i, |u i|² w i ≥ δ ∑ i, w i`, then `‖∑ i, u i • v i‖² ≥ (2 ρ - 1) δ ‖x‖²`. -/
theorem relative_lower [Nonempty I] (hd : DiagonalShare x v ρ) (hρ : 1 ≤ 2 * ρ)
    (u : I → ℂ) {δ : ℝ} (hu : δ * ∑ i, w i ≤ ∑ i, ‖u i‖ ^ 2 * w i) :
    (2 * ρ - 1) * δ * ‖x‖ ^ 2 ≤ ‖∑ i, u i • v i‖ ^ 2 := by
  obtain ⟨c, hc⟩ := h.row
  have he : ‖x‖ ^ 2 = c * ∑ i, w i := by
    calc
      _ = (⟪∑ i, v i, x⟫_ℂ).re := by rw [h.sum_eq, re_inner_self]
      _ = _ := by rw [sum_inner, Complex.re_sum, mul_sum]; exact sum_congr rfl fun i _ ↦ hc i
  have hp : 0 ≤ c := nonneg_of_mul_nonneg_left (he ▸ sq_nonneg ‖x‖)
    (sum_pos (fun i _ ↦ h.pos i) univ_nonempty)
  refine le_trans ?_ (h.norm_sq_ge hd u)
  rw [mul_assoc, he]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hρ)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hu hp).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [hc, mul_left_comm]

end PositiveExpansion

end ManyBody

end

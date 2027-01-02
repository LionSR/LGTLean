/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicSpacing
import LGTLean.Models.SU3Vertex.GroundOverlaps
import LGTLean.Net.PositiveLower

/-!
# The large-excess Gram matrix in ground-state units

The weighted Gram kernel converges to the identity in
row-sum norm with a bound independent of the site.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

open ManyBody ManyBody.InversePositive ManyBody.ThreeTerm

variable (N n t : ℕ)

def gram (i j : ℕ) := (⟪ketAt N t i, ketAt N t j⟫_ℂ).re

def common := (⟪ketAt (n + 1) t 0, equalLegs.ground false (n + 1) t⟫_ℂ).re

theorem common_row {i : ℕ} (hi : i ≤ n + 1) :
    (⟪ketAt (n + 1) t i, equalLegs.ground false (n + 1) t⟫_ℂ).re = common n t :=
  congrArg Complex.re (equalLegs.ground_inner false _ _ hi)

theorem identity :
    GramIdentity (n + 1) down (up (n + 1)) (equalLegs.amplitude n t) (diag (n + 1) t)
      (gram (n + 1) t) (common n t) where
  nn i hi j hj := by
    obtain ⟨r, hr, he⟩ := equalLegs.signedKet_pos false (n + 1) t hi hj
    rw [gram, ketAt, he, Complex.ofReal_re]
    exact hr.le
  row i hi := by
    rw [← Fin.sum_univ_eq_sum_range, ← common_row n t hi,
      ← (equalLegs.ground_expansion false n t).sum_eq, inner_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [groundTerm, inner_smul_right, Complex.re_ofReal_mul]
    rfl
  pair i hi j hj := by
    have h := inner_cubicOperator (harmonicAt (n + 1) t i) (harmonicAt (n + 1) t j)
    rw [action _ _ hi, action _ _ hj, inner_sub_left, inner_add_left, inner_sub_right,
      inner_add_right] at h
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at hh
    unfold gram
    linarith only [hh]

theorem gram_bound {i : ℕ} (hi : i ≤ n + 1) :
    (t : ℝ) ^ 2 * (common n t - equalLegs.amplitude n t i * gram (n + 1) t i i) ≤
      4 * (n + 1 : ℝ) ^ 3 * common n t := by
  have hh := (identity n t).diagonal (residual n t) (gap (n + 1) t) (by positivity) hi
  simp only [down, Nat.cast_add, Nat.cast_one] at hh
  linarith only [hh]

/-- Enough excess gives a quantitative lower Riesz bound. -/
theorem share {δ : ℝ} (ht : 0 < t) (hd : 4 * (n + 1 : ℝ) ^ 3 ≤ δ * (t : ℝ) ^ 2) :
    DiagonalShare (equalLegs.ground false (n + 1) t)
      (equalLegs.groundTerm false n t) (1 - δ) := by
  intro i
  have hi : i.val ≤ n + 1 := by omega
  have hh : (1 - δ) * common n t ≤ equalLegs.amplitude n t i * gram (n + 1) t i i := by
    have hc := (identity n t).common_nonneg (residual n t)
    apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ) ^ 2 by positivity)
    linarith only [gram_bound n t hi, mul_le_mul_of_nonneg_right hd hc]
  rw [← common_row n t hi] at hh
  simp only [groundTerm, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (equalLegs.amplitude_pos n t hi).le

end LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

end

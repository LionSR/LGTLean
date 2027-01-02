/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.Minimax

/-!
# Uniform support within a constant factor of optimal

For ε ≤ 1/8 the prescribed support budget never exceeds
nineteen times *any* budget that works uniformly. This includes
the rounded binary choice, in every finite dimension.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

namespace Suffices

variable {n r b : ℕ} {ε : ℝ}

private theorem cost (h : Suffices n ε r) (he : 0 < ε) (hr : 4 * r ≤ n + 1)
    (hn : 16 ≤ n + 1) {a : ℝ} (ha : 0 ≤ a) (hl : a ≤ 9 / 2 * (-Real.log (4 * ε))) :
    (n + 3 : ℝ) * a ≤ (8 * (r : ℝ)) ^ 2 := by
  have hs := h.exponential hr
  rw [div_le_iff₀ (by norm_num), mul_comm ε,
    ← Real.le_log_iff_exp_le (by positivity), neg_le, le_div_iff₀ (by positivity)] at hs
  have hh : (n + 3 : ℝ) ≤ 9 / 8 * (n + 1 : ℝ) := by
    have ht : (16 : ℝ) ≤ n + 1 := by exact_mod_cast hn
    linarith only [ht]
  linarith only [mul_le_mul_of_nonneg_right hh ha, hs,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (n + 1 : ℝ) by positivity), sq_nonneg (r : ℝ)]

theorem radius_le (h : Suffices n ε r) (he : 0 < ε) (he' : ε ≤ 1 / 8) :
    min (n + 2) (2 * radius n (ε / 2) + 3) ≤ 19 * r := by
  have hp := h.positive
  by_cases hb : 4 * r ≤ n + 1 ∧ 16 ≤ n + 1
  · have hl : -Real.log (ε / 2) ≤ 9 / 2 * (-Real.log (4 * ε)) := by
      have ht := Real.log_le_log (by positivity : 0 < 4 * ε)
        (show 4 * ε ≤ 2⁻¹ by linarith)
      rw [Real.log_mul (by norm_num) he.ne', Real.log_inv,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at ht
      rw [Real.log_mul (by norm_num) he.ne', Real.log_div he.ne' (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast at ht ⊢
      linarith only [ht, Real.log_two_gt_d9]
    have hh : radius n (ε / 2) ≤ 8 * r := by
      rw [radius, Nat.ceil_le, Real.sqrt_le_left (by positivity)]
      push_cast
      exact h.cost he hb.1 hb.2 (neg_nonneg.mpr (Real.log_nonpos (by positivity)
        (by linarith only [he']))) hl
    omega
  · omega

theorem binarySupport_le (h : Suffices n (2 ^ b : ℝ)⁻¹ r) (hb : 3 ≤ b) :
    binarySupport n b ≤ 19 * r := by
  unfold binarySupport
  have hp := h.positive
  by_cases hs : 4 * r ≤ n + 1 ∧ 16 ≤ n + 1
  · have hl : (7 : ℝ) / 10 * (b + 1) ≤ 9 / 2 * (-Real.log (4 * (2 ^ b : ℝ)⁻¹)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_inv, Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have ht : (3 : ℝ) ≤ b := by exact_mod_cast hb
      push_cast
      linarith only [ht, Real.log_two_gt_d9,
        mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
          (show 0 ≤ (b : ℝ) - 2 by linarith only [ht])]
    have hh : binaryWidth n b ≤ 8 * r := by
      rw [binaryWidth_le]
      have hx : 7 * (n + 3 : ℝ) * (b + 1) ≤ 10 * (8 * (r : ℝ)) ^ 2 := by
        linarith only [h.cost (by positivity) hs.1 hs.2 (by positivity) hl]
      exact_mod_cast hx
    omega
  · omega

end Suffices

end LGT.SU3Vertex.LoopChart.LoopChain

end

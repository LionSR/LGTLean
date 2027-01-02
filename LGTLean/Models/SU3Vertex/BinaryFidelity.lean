/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.IntegerCompression

/-!
# Integer-only accuracy tests

For target infidelity 2⁻ᵇ every choice of radius, margin and
output ceiling can be checked using natural numbers alone.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm.RatioData

variable {b w k S : ℕ}

theorem binary_radius (hw : 7 * (n + 3) * (b + 1) ≤ 10 * w ^ 2) :
    radius n ((2 ^ b : ℝ)⁻¹ / 2) ≤ w := by
  have hw' : 7 * (n + 3 : ℝ) * (b + 1) ≤ 10 * (w : ℝ) ^ 2 := by exact_mod_cast hw
  rw [radius, Nat.ceil_le, Real.sqrt_le_left (Nat.cast_nonneg _),
    Real.log_div (by positivity) (by norm_num), Real.log_inv, Real.log_pow]
  have h₂ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show 0 ≤ (n + 3 : ℝ) * (b + 1) by positivity)
  linarith only [hw', h₂, show 0 ≤ (n + 3 : ℝ) * (b + 1) by positivity]

/-- The integer tests used by the companion block implementation. -/
theorem binary_ground (hb : 0 < b) (hw : 7 * (n + 3) * (b + 1) ≤ 10 * w ^ 2)
    (hk : (w + 1) ^ 2 * 2 ^ b ≤ 7 ^ (2 * k)) (hS : 8 * (w + 2) * (2 * w + 3) * 2 ^ b ≤ S) :
    let D := Q.ratioData n t
    let x := Q.ground s (n + 1) t
    let y := Q.integerState s n t w k S
    (D.selected w).card ≤ min (n + 2) (2 * w + 3) ∧
      (∀ i ∈ D.selected w, D.integers k S i ≤ S) ∧
      (D.totalWork w k : ℝ) ≤ 10 * Real.sqrt (n + 1) + 6 * (w + 1 + k) ∧
      y ∈ sector (Q.weight (n + 1) t s) ∧ y ≠ 0 ∧
      1 - (2 ^ b : ℝ)⁻¹ ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have he : 0 < (2 ^ b : ℝ)⁻¹ := by positivity
  have he' : (2 ^ b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hb.ne')
  apply Q.integer_ground s n t he he' (binary_radius n hw)
  · rw [padding_le he, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast hk
  · rw [ceiling_le he, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hh : 8 * (w + 1 + 1) * (2 * (w + 1) + 1) * 2 ^ b ≤ S := by
      rw [show 2 * (w + 1) + 1 = 2 * w + 3 by omega]
      exact hS
    exact_mod_cast hh

end LGT.SU3Vertex.LoopChart.LoopChain

end

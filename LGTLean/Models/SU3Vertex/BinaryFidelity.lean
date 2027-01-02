/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.IntegerCompression

/-!
# Conditions on integers for the squared fidelity `1 - 2⁻ᵇ`

## Setting

The zero eigenvector `ψ` of the seventh Casimir operator on a sector of dimension `d = n + 2` has
an approximation `y = Q.integerState s n t w k S` by at most `2w + 3` naive kets with integer
coefficients at most `S`. Here `Q : LoopChain` and `s` describe the sector, `t` is the number of
determinant creators in each naive ket, and `k` is the number of equations added on each side of an
interval on which the equations for the coefficients are solved. `integer_ground` gives conditions
on `w`, `k`, `S`, in terms of logarithms and square roots, for squared fidelity at least `1 - ε`.
For `ε = 2⁻ᵇ` this file replaces them by inequalities between natural numbers.

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.binary_ground`: if `b ≥ 1` and

    7 (n + 3)(b + 1) ≤ 10 w²,  (w + 1)² 2ᵇ ≤ 7^{2k},  8 (w + 2)(2w + 3) 2ᵇ ≤ S,

then `y` is a nonzero vector of the sector with `|⟨y, ψ⟩|² ≥ (1 - 2⁻ᵇ) ‖y‖² ‖ψ‖²`, and the systems
solved have together at most `10 √(n + 1) + 6(w + 1 + k)` unknowns. The first condition suffices
because `log 2 < 7/10`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm.RatioData

variable {b w k S : ℕ}

/-- If `7 (n + 3)(b + 1) ≤ 10 w²`, then `⌈√((n + 3) log(2^{b+1}))⌉ ≤ w`. -/
theorem binary_radius (hw : 7 * (n + 3) * (b + 1) ≤ 10 * w ^ 2) :
    radius n ((2 ^ b : ℝ)⁻¹ / 2) ≤ w := by
  have hw' : 7 * (n + 3 : ℝ) * (b + 1) ≤ 10 * (w : ℝ) ^ 2 := by exact_mod_cast hw
  rw [radius, Nat.ceil_le, Real.sqrt_le_left (Nat.cast_nonneg _),
    Real.log_div (by positivity) (by norm_num), Real.log_inv, Real.log_pow]
  have h₂ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show 0 ≤ (n + 3 : ℝ) * (b + 1) by positivity)
  linarith only [hw', h₂, show 0 ≤ (n + 3 : ℝ) * (b + 1) by positivity]

/-- **Squared fidelity `1 - 2⁻ᵇ`.** Let `b ≥ 1`, `7 (n + 3)(b + 1) ≤ 10 w²`, `(w + 1)² 2ᵇ ≤ 7^{2k}`
and `8 (w + 2)(2w + 3) 2ᵇ ≤ S`. Then `y = Q.integerState s n t w k S` has at most
`min(n + 2, 2w + 3)` terms with coefficients at most `S`, the systems solved have together at most
`10 √(n + 1) + 6(w + 1 + k)` unknowns, and `y` is a nonzero vector of the sector with
`|⟨y, x⟩|² ≥ (1 - 2⁻ᵇ) ‖x‖² ‖y‖²` for the zero eigenvector `x`. -/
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

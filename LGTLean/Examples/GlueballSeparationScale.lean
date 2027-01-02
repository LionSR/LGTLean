/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballRestComparison
import LGTLean.Reduction.BlochFirstMomentum

/-!
# Constants for the separation of the glueball energies above the mass

On a torus of side `L`, the energy of the first glueball band of `SU(N)` at momentum `k` exceeds
the mass by at least `orientedLower N D a x · ∑_μ (1 - cos k_μ)`, and by at most
`2 tailConstant D · x² / a · (1 - cos (2 π / L))` at the least nonzero momentum. The rest of the
spectrum is higher by at least `a g / 4`. This file combines these bounds into multiples of
`x² / a` and of `x² / (a L²)`.

Here `g` is the constant of the gap above the band, `firstMomentumWeight L = 1 - cos (2 π / L)`,
and `orientedLower` is a multiple of `x² / a` defined in
`LGTLean/Examples/GlueballRestComparison.lean`.

## Main definitions

* `LGT.YangMills.glueballSeparationConstant`: the coefficient of the lower bounds.
* `LGT.YangMills.glueballSeparationUpper`: the coefficient of the upper bound.

## Main results

* `LGT.YangMills.glueball_separation_scale`: the inequalities between the constants.
-/

noncomputable section

namespace LGT.YangMills

/-- The coefficient `min (orientedLower N D 1 1) (g / 4)` of `x² / a` in the lower bounds on the
energies above the mass. -/
def glueballSeparationConstant (N D : ℕ) (g : ℝ) : ℝ :=
  min (orientedLower N D 1 1) (g / 4)

/-- The coefficient `(1 + 2 tailConstant D) · 2 π²` of `x² / (a L²)` in the upper bound on the
energy at the least nonzero momentum. -/
def glueballSeparationUpper (D : ℕ) : ℝ :=
  (1 + 2 * tailConstant D) * (2 * Real.pi ^ 2)

theorem glueballSeparationConstant_pos {N D : ℕ} (hN : 3 ≤ N) (hD : 2 ≤ D)
    {g : ℝ} (hg : 0 < g) : 0 < glueballSeparationConstant N D g :=
  lt_min (orientedLower_pos hN hD zero_lt_one one_ne_zero) (by positivity)

theorem glueballSeparationUpper_pos (D : ℕ) : 0 < glueballSeparationUpper D := by
  have := tailConstant_nonneg D
  unfold glueballSeparationUpper
  positivity

/-- Let `b = glueballSeparationConstant N D g · x² / a` and `δ = orientedLower N D a x`, with
`N ≥ 3`, `D ≥ 2`, `L ≥ 2`, `x ≠ 0`, `|x| ≤ a`, `g > 0` and `q ≥ 1`. Then `0 < b / L² ≤ b`,
`b / L² ≤ δ (1 - cos (2 π / L))`, `b ≤ 2 q δ` and `b ≤ a g / 4`. Moreover `2 tailConstant D (x² / a)
(1 - cos (2 π / L)) ≤ glueballSeparationUpper D · x² / (a L²)`. -/
theorem glueball_separation_scale {N D L : ℕ} (hN : 3 ≤ N) (hD : 2 ≤ D) (hL : 2 ≤ L)
    {a x g : ℝ} (ha : 0 < a) (hx : x ≠ 0) (hg : 0 < g) (hxa : |x| ≤ a)
    {q : ℕ} (hq : 0 < q) :
    let b := glueballSeparationConstant N D g * (x ^ 2 / a)
    let δ := orientedLower N D a x
    0 < b / (L : ℝ) ^ 2 ∧ b / (L : ℝ) ^ 2 ≤ b ∧
    b / (L : ℝ) ^ 2 ≤ δ * firstMomentumWeight L ∧ b ≤ 2 * q * δ ∧ b ≤ a * g / 4 ∧
    x ^ 2 / a * (2 * tailConstant D) * firstMomentumWeight L ≤
      glueballSeparationUpper D * (x ^ 2 / a) / (L : ℝ) ^ 2 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hl : 0 < (L : ℝ) ^ 2 := by positivity
  have ht := tailConstant_nonneg D
  have hh : orientedLower N D 1 1 * (x ^ 2 / a) = orientedLower N D a x := by
    unfold orientedLower
    split_ifs <;> ring
  have hδ := orientedLower_pos hN hD ha hx
  have hp := glueballSeparationConstant_pos hN hD hg
  have hle : glueballSeparationConstant N D g * (x ^ 2 / a) ≤ orientedLower N D a x :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ x ^ 2 / a)).trans_eq hh
  refine ⟨by positivity, div_le_self (by positivity) (one_le_pow₀ hL'), ?_, ?_, ?_, ?_⟩
  · have h₁ : 1 / (L : ℝ) ^ 2 ≤ firstMomentumWeight L :=
      (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 8) hl.le).trans
        (firstMomentumWeight_bounds hL).1
    rw [div_eq_mul_one_div]
    exact mul_le_mul hle h₁ (by positivity) hδ.le
  · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact hle.trans (le_mul_of_one_le_left hδ.le (by linarith))
  · have hx' : x ^ 2 / a ≤ a := by
      apply (div_le_iff₀ ha).2
      rw [← sq, ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hxa 2
    exact (mul_le_mul (min_le_right _ _) hx' (by positivity)
      (by positivity : 0 ≤ g / 4)).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left (firstMomentumWeight_bounds hL).2
      (by positivity : 0 ≤ x ^ 2 / a * (2 * tailConstant D))).trans ?_
    unfold glueballSeparationUpper
    rw [← mul_div_assoc]
    have hπ : 0 ≤ x ^ 2 / a * (2 * Real.pi ^ 2) := by positivity
    exact div_le_div_of_nonneg_right (by linarith only [hπ]) hl.le

end LGT.YangMills

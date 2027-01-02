/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Square
import LGTLean.Examples.IsingBoundary.Variance

/-!
# The square-torus comparison

The loss in the comparison is 12 L⁶ / m², where m is the axial lower
bound in (46b) and its translates. Consequently a lower bound c/L⁵
for the axial correlations costs L¹⁶ altogether. This file proves the
finite implication only.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕊" => (Fin 2 → ZMod L) → ZMod 2

variable {h : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {m : ℝ}

theorem compare_torus {K : ℝ} (hK : 0 ≤ K) {X : Type*} [PseudoMetricSpace X] {f : 𝕊 → X}
    (hc : spread h f ≤ K * mass h * pairEnergy univ h f) (hm : AxisBound h m) :
    m ^ 2 * spread h f ≤
      2 * K * (L : ℝ) ^ 4 * mass h * (axisEnergy h f 0 + axisEnergy h f 1) := by
  have hh : 0 ≤ mass h := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg m),
    mul_le_mul_of_nonneg_left (hm.pairEnergy f) (show 0 ≤ K * mass h by positivity)]

variable {X : Type*} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
  {f : ((Fin 2 → ZMod L) → ZMod 2) → X}

/-- The square-torus comparison, allowing functions in a real
inner product space, including complex scalars. -/
theorem torus_variance_bound {K : ℝ} (hK : 0 ≤ K)
    (hc : spread h f ≤ K * mass h * pairEnergy univ h f)
    (hm : AxisBound h m) (hh : 0 < mass h) :
    m ^ 2 * (∑ u, law h u * ‖f u - ∑ v, law h v • f v‖ ^ 2) ≤ K * (L : ℝ) ^ 4 *
      ∑ μ : Fin 2, ∑ x : 𝕍, ∑ u, law h u *
        ‖f u - f (u + pairCharge x (x + Pi.single μ 1))‖ ^ 2 := by
  rw [variance_eq_half _ (sum_law hh), Fin.sum_univ_two]
  simp only [← dist_eq_norm, law, div_mul_div_comm]
  simp only [div_mul_eq_mul_div, ← sum_div, ← add_div]
  change m ^ 2 * (spread h f / (mass h * mass h) / 2) ≤
    K * (L : ℝ) ^ 4 * ((axisEnergy h f 0 + axisEnergy h f 1) / mass h)
  field_simp
  linarith only [compare_torus hK hc hm]

omit [InnerProductSpace ℝ X] in
theorem HasComparison.torus_size (hc : HasComparison h f) :
    spread h f ≤ 12 * (L : ℝ) ^ 2 * mass h * pairEnergy univ h f := by
  have hs : Fintype.card (Fin 2 → ZMod L) = L ^ 2 := by simp
  simpa only [hs, Nat.cast_pow] using hc.size

theorem HasComparison.torus_variance (hc : HasComparison h f)
    (hm : AxisBound h m) (hh : 0 < mass h) :
    m ^ 2 * (∑ u, law h u * ‖f u - ∑ v, law h v • f v‖ ^ 2) ≤ 12 * (L : ℝ) ^ 6 *
      ∑ μ : Fin 2, ∑ x : 𝕍, ∑ u, law h u *
        ‖f u - f (u + pairCharge x (x + Pi.single μ 1))‖ ^ 2 := by
  rw [show 12 * (L : ℝ) ^ 6 = 12 * (L : ℝ) ^ 2 * (L : ℝ) ^ 4 by ring]
  exact torus_variance_bound (by positivity) hc.torus_size hm hh

end LGT.Ising.Boundary

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Limits
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Variance in the squared-moment measure

We normalize the squared moments to a probability. The test function
may take values in any real inner product space.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {X J : Type*} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype J]

theorem variance_eq_half (p : J → ℝ) (hp : ∑ i, p i = 1) (f : J → X) :
    (∑ i, p i * ‖f i - ∑ j, p j • f j‖ ^ 2) =
      (∑ i, ∑ j, p i * p j * dist (f i) (f j) ^ 2) / 2 := by
  let c := ∑ j, p j • f j
  let g (i : J) := f i - c
  have hc : ∑ i, p i • g i = 0 := by
    simp only [g, smul_sub, sum_sub_distrib, ← sum_smul, hp, one_smul, c, sub_self]
  have he (i : J) : (∑ j, p i * p j * dist (f i) (f j) ^ 2) =
      p i * ‖g i‖ ^ 2 + p i * ∑ j, p j * ‖g j‖ ^ 2 := by
    have hz : ∑ j, p j * ⟪g i, g j⟫_ℝ = 0 := by
      simp only [← real_inner_smul_right, ← inner_sum, hc, inner_zero_right]
    calc
      _ = ∑ j, (p i * ‖g i‖ ^ 2 * p j - 2 * p i * (p j * ⟪g i, g j⟫_ℝ)
          + p i * (p j * ‖g j‖ ^ 2)) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [dist_eq_norm, show f i - f j = g i - g j by unfold g; abel, norm_sub_sq_real]
        ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, hz, mul_one,
          mul_zero, sub_zero]
  change ∑ i, p i * ‖g i‖ ^ 2 = _
  simp only [he, sum_add_distrib, ← sum_mul, hp, one_mul]
  ring

variable [DecidableEq J] {h : (J → ZMod 2) → ℝ} {f : (J → ZMod 2) → X}

theorem HasComparison.variance (hc : HasComparison h f) (hm : 0 < mass h) :
    (∑ u, law h u * ‖f u - ∑ v, law h v • f v‖ ^ 2) ≤ 6 * (Fintype.card J : ℝ) *
      ∑ x, ∑ y, ∑ u, min (law h u) (law h (u + pairCharge x y)) *
        ‖f u - f (u + pairCharge x y)‖ ^ 2 := by
  rw [variance_eq_half _ (sum_law hm)]
  simpa only [dist_eq_norm] using hc.normalized hm

end LGT.Ising.Boundary

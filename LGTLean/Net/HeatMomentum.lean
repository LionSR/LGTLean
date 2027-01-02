/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The lattice dispersion on the momentum cube

The Laplacian of the lattice `ℤ^D` has the symbol `∑ i, (2 - 2 cos k_i)` for momenta `k` in the cube
`[-π, π]^D` (`LGT.brillouinZone D`, the closed ball of radius `π` in the maximum norm). This file
compares it, one coordinate at a time, with the symbol `∑ i, k_i²` (`LGT.momentumSq k`) of the
Laplacian of `ℝ^D`:

`(4/π²) x² ≤ 2 - 2 cos x ≤ x²` and `x² - (2 - 2 cos x) ≤ x⁴`,

where the lower bound holds for `|x| ≤ π` and the others for all real `x`. Outside the cube
`∑ i, k_i² ≥ 1`.

## Main definitions

* `LGT.brillouinZone`, `LGT.momentumSq`: the cube and the squared Euclidean norm.

## Main results

* `LGT.wave_ge_sq`, `LGT.wave_le_sq`, `LGT.sq_sub_wave_le`: the inequalities for `2 - 2 cos x`.
-/

open Finset Real Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ}

/-- The cube `[-π, π]^D` of momenta, as the closed ball of radius `π` in the maximum norm. -/
def brillouinZone (D : ℕ) := Metric.closedBall (0 : Fin D → ℝ) π

/-- The squared Euclidean norm `∑ i, k_i²` of a momentum. -/
def momentumSq (k : Fin D → ℝ) := ∑ i, (k i) ^ 2

theorem momentumSq_nonneg (k : Fin D → ℝ) : 0 ≤ momentumSq k :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

@[fun_prop] theorem continuous_momentumSq : Continuous (momentumSq (D := D)) := by
  unfold momentumSq
  fun_prop

/-- The square of the maximum norm is at most `∑ i, k_i²`. -/
theorem norm_sq_le_momentumSq (k : Fin D → ℝ) : ‖k‖ ^ 2 ≤ momentumSq k := by
  have he : ‖k‖ ≤ √(momentumSq k) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (single_le_sum (f := fun i ↦ (k i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i))
  simpa only [sq_sqrt (momentumSq_nonneg k)] using pow_le_pow_left₀ (norm_nonneg _) he 2

theorem mem_brillouinZone {k : Fin D → ℝ} :
    k ∈ brillouinZone D ↔ ‖k‖ ≤ π := by simp [brillouinZone]

theorem mem_brillouinZone_iff {k : Fin D → ℝ} :
    k ∈ brillouinZone D ↔ ∀ i, |k i| ≤ π := by
  simp only [mem_brillouinZone, pi_norm_le_iff_of_nonneg pi_pos.le, Real.norm_eq_abs]

/-- Outside the cube `[-π, π]^D`, `∑ i, k_i² ≥ 1`. -/
theorem momentumSq_outside {k : Fin D → ℝ} (hk : k ∉ brillouinZone D) :
    1 ≤ momentumSq k := by
  rw [mem_brillouinZone, not_le] at hk
  exact le_trans (by nlinarith [Real.pi_gt_three] : 1 ≤ ‖k‖ ^ 2) (norm_sq_le_momentumSq k)

/-- `2 - 2 cos x = 4 sin² (x/2)`. -/
theorem wave_eq_sin_sq (x : ℝ) : 2 - 2 * cos x = 4 * sin (x / 2) ^ 2 := by
  have hh := cos_two_mul (x / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hh
  linarith [sin_sq_add_cos_sq (x / 2)]

/-- `2 - 2 cos x ≤ x²` for all real `x`. -/
theorem wave_le_sq (x : ℝ) : 2 - 2 * cos x ≤ x ^ 2 := by
  rw [wave_eq_sin_sq]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := x / 2)) 2
  rw [sq_abs, sq_abs] at hs
  linarith

/-- `(4/π²) x² ≤ 2 - 2 cos x` for `|x| ≤ π`. -/
theorem wave_ge_sq {x : ℝ} (hx : |x| ≤ π) : 4 / π ^ 2 * x ^ 2 ≤ 2 - 2 * cos x := by
  rw [← cos_abs, wave_eq_sin_sq]
  have h := pow_le_pow_left₀ (by positivity)
    (mul_le_sin (by positivity : 0 ≤ |x| / 2) (by linarith)) 2
  rw [mul_pow, div_pow, div_pow, sq_abs] at h
  linarith

/-- `x² - (2 - 2 cos x) ≤ x⁴` for all real `x`. -/
theorem sq_sub_wave_le (x : ℝ) : x ^ 2 - (2 - 2 * cos x) ≤ x ^ 4 := by
  by_cases hx : |x| ≤ 1
  · have h := (abs_le.mp (cos_bound hx)).2
    rw [(by decide : Even (4 : ℕ)).pow_abs] at h
    linarith [show 0 ≤ x ^ 4 by positivity]
  have h : 1 ≤ x ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one (le_of_not_ge hx) 2
  nlinarith [cos_le_one x, sq_nonneg (x ^ 2 - 1)]

end LGT

end

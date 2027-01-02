/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Step
import LGTLean.Net.SpectralFlow.TimeScale

/-!
# From a dynamical estimate to locality of the generator

For two Hamiltonians inducing almost the same evolution of a term, bound the difference
of their contributions to spectral flow. The first absolute moment costs
only an inverse bandwidth, independently of the filter index.

This belongs with the spectral filters in QICLean once the local net interface is settled.
-/

open MeasureTheory SpectralFilter LGT.PeriodicAverage

noncomputable section

namespace ManyBody.SpectralFlow

variable {A : Type*} [CStarAlgebra A] {p : ℕ} {s M C v c r : ℝ} {H D B : A}

theorem moment_one_le (hp : 1 ≤ p) (hs : 0 < s) :
    moment p s 1 ≤ timeScale s := by
  rw [moment, ← integral_timeProfile hs]
  refine integral_mono (integrable_abs_balancedKernel_mul_pow hp hs 1) (integrable_timeProfile hs)
      fun t ↦ ?_
  rw [pow_one]
  exact (first_moment_le hp s t).trans (mul_le_of_le_one_right (timeProfile_nonneg s t)
    ((mul_le_of_le_one_right (residual_pos ..).le
      (residual_le_one ..)).trans (residual_le_one ..)))

private theorem primitive_sub_le (hM : 0 ≤ M) (hC : 0 ≤ C) (hv : 0 < v)
    (h : ∀ t, ‖flow H t B - flow D t B‖ ≤ M * min 2 (C * Real.exp (v * |t| - c * r)))
    (t : ℝ) :
    ‖primitive H B t - primitive D B t‖ ≤ M * min 2 (C * Real.exp (v * |t| - c * r)) * |t| := by
  rw [primitive, primitive, ← intervalIntegral.integral_sub
    ((continuous_flow H B).intervalIntegrable _ _) ((continuous_flow D B).intervalIntegrable _ _)]
  have h1 (u) (hu : u ∈ Set.uIoc 0 t) :
      ‖flow H u B - flow D u B‖ ≤ M * min 2 (C * Real.exp (v * |t| - c * r)) :=
    (h u).trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub
        (mul_le_mul_of_nonneg_left (abs_le_of_uIoc hu) hv.le) le_rfl)) hC)) hM)
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const h1

/-- **Locality of the generator.** A clipped exponential Lieb–Robinson bound suffices. -/
theorem generator_sub_le (hp : 1 ≤ p) (hs : 0 < s) (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hv : 0 < v) (hc : 0 < c) (hr : 0 ≤ r)
    (h : ∀ t, ‖flow H t B - flow D t B‖ ≤ M * min 2 (C * Real.exp (v * |t| - c * r))) :
    ‖generator p s H B - generator p s D B‖ ≤
      M * timeScale s * (2 + C * Real.exp (c / 2)) * Real.exp
        (-(2 * (spatialRate s v c / p) * r ^ kernelExponent p) -
          2 * spatialRate s v c * r ^ kernelExponent 1) := by
  let z := (2 + C * Real.exp (c / 2)) * Real.exp
    (-(2 * (spatialRate s v c / p) * r ^ kernelExponent p) -
      2 * spatialRate s v c * r ^ kernelExponent 1)
  rw [generator, generator, ← integral_sub (integrable_generator hp hs hH B)
    (integrable_generator hp hs hD B)]
  refine (norm_integral_le_of_norm_le ((integrable_timeProfile hs).mul_const (M * z))
    (.of_forall fun t ↦ ?_)).trans_eq ?_
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    let y := min 2 (C * Real.exp (v * |t| - c * r))
    have hy : 0 ≤ y := by unfold y; positivity
    refine (mul_le_mul_of_nonneg_left (primitive_sub_le hM hC hv h t) (abs_nonneg _)).trans ?_
    calc |balancedKernel p s t| * (M * y * |t|) =
          M * (|balancedKernel p s t| * |t| * y) := by ring
      _ ≤ M * (timeProfile s t * (residual 1 (s * t) * residual p (s * t)) * y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (first_moment_le hp s t) hy) hM
      _ ≤ timeProfile s t * (M * z) := by
        rw [mul_assoc, mul_left_comm M]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (paired_cone_le hp hs hC hv hc hr t) hM)
          (timeProfile_nonneg s t)
  rw [integral_mul_const, integral_timeProfile hs]
  unfold z
  ring

end ManyBody.SpectralFlow

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Torelon.GridAverage
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The difference between a noncompact and an antiperiodic direction

For `N ≥ 2` and `x > 0`

`∑_j ∫_{-π}^{π} (cos q - cos q_j) e^{x (cos q + cos q_j)} dq > 0`  (`momentumFactor_pos`),

with the half-shifted momenta `q_j = π (2 j + 1) / N`. In terms of `I_0`, `I_1` and the average
`S_0(x)` of `e^{x cos q_j}` this says that `S_0 / I_0` decreases. It is the factor that decides the
sign of the one-loop splitting in arXiv:2612.00849.

*Proof.* Let `P(x)` be the left side. An integration by parts in `q` gives
`(x P(x))' = (∫ e^{x cos q} dq) · ∑_j (x sin² q_j - cos q_j) e^{x cos q_j}`, which is positive by
`gridSum_pos`.
-/

open Finset MeasureTheory
open scoped Interval

namespace LGT.Torelon

/-- The integral of `cosⁿ q e^{x cos q}` over a period. -/
noncomputable def cosMoment (n : ℕ) (x : ℝ) : ℝ :=
  ∫ q in (-Real.pi)..Real.pi, Real.cos q ^ n * Real.exp (x * Real.cos q)

/-- The sum of `cosⁿ q_j e^{x cos q_j}` over the half-shifted momenta. -/
noncomputable def cosSum (N n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range N, Real.cos (gridMom N j) ^ n * Real.exp (x * Real.cos (gridMom N j))

/-- The factor that compares the noncompact direction with the antiperiodic one. -/
noncomputable def momentumFactor (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range N, ∫ q in (-Real.pi)..Real.pi, (Real.cos q - Real.cos (gridMom N j)) *
    Real.exp (x * (Real.cos q + Real.cos (gridMom N j)))

theorem hasDerivAt_cosMoment (n : ℕ) (x : ℝ) :
    HasDerivAt (cosMoment n) (cosMoment (n + 1) x) x := by
  have hF (n : ℕ) (x : ℝ) : Continuous fun q : ℝ ↦ Real.cos q ^ n * Real.exp (x * Real.cos q) := by
    fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q ↦ Real.cos q ^ n * Real.exp (x * Real.cos q))
    (F' := fun x q ↦ Real.cos q ^ (n + 1) * Real.exp (x * Real.cos q))
    (bound := fun _ ↦ Real.exp (|x| + 1)) (Metric.ball_mem_nhds x one_pos)
    (.of_forall fun y ↦ (hF n y).aestronglyMeasurable) ((hF n x).intervalIntegrable _ _)
    (hF (n + 1) x).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · refine .of_forall fun q _ y hy ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy' : |y| ≤ |x| + 1 := by
      have := abs_sub_abs_le_abs_sub y x
      linarith
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc |Real.cos q| ^ (n + 1) * Real.exp (y * Real.cos q) ≤ 1 * Real.exp (|x| + 1) := by
          refine mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one q)) ?_
            (Real.exp_pos _).le zero_le_one
          refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one q)).trans hy'
      _ = _ := one_mul _
  · refine .of_forall fun q _ y _ ↦ ?_
    have h := ((hasDerivAt_id' y).mul_const (Real.cos q)).exp.const_mul (Real.cos q ^ n)
    convert h using 1
    ring

theorem hasDerivAt_cosSum (N n : ℕ) (x : ℝ) :
    HasDerivAt (cosSum N n) (cosSum N (n + 1) x) x := by
  unfold cosSum
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have h := ((hasDerivAt_id' x).mul_const (Real.cos (gridMom N j))).exp.const_mul
    (Real.cos (gridMom N j) ^ n)
  convert h using 1
  ring

/-- Integration by parts: `∫ (x sin² q - cos q) e^{x cos q} dq = 0`. -/
theorem cosMoment_parts (x : ℝ) :
    x * (cosMoment 0 x - cosMoment 2 x) = cosMoment 1 x := by
  have h : ∫ q in (-Real.pi)..Real.pi, (Real.cos q ^ 1 * Real.exp (x * Real.cos q) -
      x * (Real.cos q ^ 0 * Real.exp (x * Real.cos q) -
        Real.cos q ^ 2 * Real.exp (x * Real.cos q))) = 0 := by
    have hderiv (q : ℝ) : HasDerivAt (fun q ↦ Real.sin q * Real.exp (x * Real.cos q))
        (Real.cos q ^ 1 * Real.exp (x * Real.cos q) - x * (Real.cos q ^ 0 *
          Real.exp (x * Real.cos q) - Real.cos q ^ 2 * Real.exp (x * Real.cos q))) q := by
      have h1 := (Real.hasDerivAt_sin q).mul ((Real.hasDerivAt_cos q).const_mul x).exp
      convert h1 using 1
      have := Real.sin_sq_add_cos_sq q
      linear_combination (x * Real.exp (x * Real.cos q)) * this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hderiv q)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp
  have hi (n : ℕ) : IntervalIntegrable (fun q ↦ Real.cos q ^ n * Real.exp (x * Real.cos q))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi 1) (((hi 0).sub (hi 2)).const_mul x),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi 0) (hi 2)] at h
  unfold cosMoment
  linarith

theorem momentumFactor_eq (N : ℕ) (x : ℝ) :
    momentumFactor N x = cosMoment 1 x * cosSum N 0 x - cosMoment 0 x * cosSum N 1 x := by
  have hi (n : ℕ) : IntervalIntegrable (fun q ↦ Real.cos q ^ n * Real.exp (x * Real.cos q))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [momentumFactor, cosSum, cosSum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  set c := Real.cos (gridMom N j)
  have h (q : ℝ) : (Real.cos q - c) * Real.exp (x * (Real.cos q + c)) =
      Real.exp (x * c) * (Real.cos q ^ 1 * Real.exp (x * Real.cos q)) -
        c * Real.exp (x * c) * (Real.cos q ^ 0 * Real.exp (x * Real.cos q)) := by
    rw [mul_add, Real.exp_add]; ring
  simp only [h]
  rw [intervalIntegral.integral_sub ((hi 1).const_mul _) ((hi 0).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold cosMoment
  ring

theorem cosMoment_zero_pos (x : ℝ) : 0 < cosMoment 0 x := by
  refine intervalIntegral.intervalIntegral_pos_of_pos
    ((by fun_prop : Continuous _).intervalIntegrable _ _) (fun q ↦ ?_)
    (by linarith [Real.pi_pos])
  rw [pow_zero, one_mul]
  exact Real.exp_pos _

theorem gridSum_eq (N : ℕ) (x : ℝ) :
    gridSum N x = x * (cosSum N 0 x - cosSum N 2 x) - cosSum N 1 x := by
  rw [gridSum, cosSum, cosSum, cosSum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Real.sin_sq]
  ring

/-- **The momentum factor is positive** for `N ≥ 2` and `x > 0`. -/
theorem momentumFactor_pos {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    0 < momentumFactor N x := by
  have hderiv (y : ℝ) : HasDerivAt (fun y ↦ y * momentumFactor N y)
      (cosMoment 0 y * gridSum N y) y := by
    have h1 := ((hasDerivAt_cosMoment 1 y).mul (hasDerivAt_cosSum N 0 y)).sub
      ((hasDerivAt_cosMoment 0 y).mul (hasDerivAt_cosSum N 1 y))
    have h2 := (hasDerivAt_id y).mul h1
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · have h3 := cosMoment_parts y
      rw [gridSum_eq]
      simp only [id, zero_add, one_add_one_eq_two, Pi.sub_apply, Pi.mul_apply]
      linear_combination (-cosSum N 0 y) * h3
    · simp only [id, Pi.mul_apply, Pi.sub_apply, momentumFactor_eq]
  have hmono : StrictMonoOn (fun y ↦ y * momentumFactor N y) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hderiv y).deriv]
    exact mul_pos (cosMoment_zero_pos y) (gridSum_pos hN hy)
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp only [zero_mul] at h
  exact pos_of_mul_pos_right h hx.le

end LGT.Torelon

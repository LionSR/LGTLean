/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Generator
import LGTLean.Net.FilteredIntertwiner
import QICLean.ManyBody.Hamiltonian.InteractionPicture

/-!
# One step of spectral flow

The filtered intertwiner carries one low space exactly into the next for close Hamiltonians.
It need not be unitary. The exponential of the generator is unitary and differs from the
intertwiner by at most `d² ‖B‖² (m₂ + m₁²)` for a step `H ↦ H + d B`, where `m₁, m₂` are
absolute moments of the filter. Neither the norm of the Hamiltonian nor the number of levels
enters. This gives a product construction of transport without a choice of eigenvector phases.

This file belongs with the filters in QICLean once the interface with local nets is settled.
-/

open Matrix MeasureTheory SpectralFilter LGT LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The filtered overlap with an index-uniform moment bound. -/
def LGT.balancedIntertwiner {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) (s : ℝ)
    (H H' : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : ℝ, (balancedKernel p s t : ℂ) • relativePropagator H H' t

namespace ManyBody.SpectralFlow

variable {n : Type*} [Fintype n] [DecidableEq n] {H B : Matrix n n ℂ} {p : ℕ} {s : ℝ}

theorem abs_le_of_uIoc {u t : ℝ} (hu : u ∈ Set.uIoc 0 t) : |u| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [Set.uIoc_of_le h] at hu
    rw [abs_of_pos hu.1, abs_of_nonneg h]
    exact hu.2
  · rw [Set.uIoc_of_ge h] at hu
    rw [abs_of_nonpos hu.2, abs_of_nonpos h]
    exact neg_le_neg hu.1.le

/-- The first order of the relative evolution, with a uniform remainder. -/
theorem norm_relative_sub_le (hH : H.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    ‖relativePropagator (H + B) H t - 1 - Complex.I • primitive H B t‖ ≤ |t| ^ 2 * ‖B‖ ^ 2 := by
  let U := interactionPropagator H B
  let F := fun u ↦ Complex.I • flow H u B
  have hder (u : ℝ) : HasDerivAt U (U u * F u) u := interactionPropagator_hasDerivAt H B u
  have hF : Continuous F := (continuous_const (y := Complex.I)).smul (continuous_flow H B)
  have hU : Continuous U := continuous_relativePropagator (H + B) H
  have h0 : U 0 = 1 := interactionPropagator_zero _ _
  have h1 (u : ℝ) : U u - 1 = ∫ x in (0 : ℝ)..u, U x * F x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x)
      ((hU.mul hF).intervalIntegrable _ _), h0]
  have h2 (u : ℝ) : ‖F u‖ ≤ ‖B‖ := by
    unfold F
    rw [norm_smul, Complex.norm_I, one_mul]
    exact norm_flow_le _ _ hH
  have h3 (u : ℝ) : ‖U u - 1‖ ≤ ‖B‖ * |u| := by
    rw [h1]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖B‖) fun x _ ↦ ?_).trans
      (by rw [sub_zero])
    rw [CStarRing.norm_mem_unitary_mul _ (interactionPropagator_mem_unitaryGroup hH hB x)]
    exact h2 x
  change ‖U t - 1 - Complex.I • primitive H B t‖ ≤ _
  have h4 : Complex.I • primitive H B t = ∫ x in (0 : ℝ)..t, F x :=
    (intervalIntegral.integral_smul _ _).symm
  rw [h1, h4, ← intervalIntegral.integral_sub (f := fun x ↦ U x * F x)
    ((hU.mul hF).intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖B‖ * |t| * ‖B‖)
    fun x hx ↦ ?_).trans (le_of_eq (by rw [sub_zero]; ring))
  rw [← sub_one_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul ((h3 x).trans
    (mul_le_mul_of_nonneg_left (abs_le_of_uIoc hx) (norm_nonneg _)))
    (h2 x) (norm_nonneg _) (by positivity))

private theorem norm_step_sub_le (hB : B.IsHermitian) (d : ℝ) :
    ‖hermitianUnitaryPath B d - 1 - Complex.I • (d • B)‖ ≤ |d| ^ 2 * ‖B‖ ^ 2 := by
  have h0 (t : ℝ) : hermitianUnitaryPath (0 : Matrix n n ℂ) t = 1 := by
    simp [hermitianUnitaryPath]
  have h1 (t : ℝ) : flow (0 : Matrix n n ℂ) t B = B := by
    change hermitianUnitaryPath 0 t * B * hermitianUnitaryPath 0 (-t) = _
    rw [h0, h0, one_mul, mul_one]
  simpa only [zero_add, relativePropagator, h0, mul_one, primitive, h1,
    intervalIntegral.integral_const, sub_zero] using norm_relative_sub_le isHermitian_zero hB d

theorem norm_intertwiner_sub_le (hp : 1 ≤ p) (hs : 0 < s) (hH : H.IsHermitian)
    (hB : B.IsHermitian) (d : ℝ) :
    ‖balancedIntertwiner p s (H + d • B) H - 1 - Complex.I • (d • generator p s H B)‖ ≤
      moment p s 2 * (|d| ^ 2 * ‖B‖ ^ 2) := by
  have hd : (d • B).IsHermitian := hB.smul (IsSelfAdjoint.all d)
  let f := balancedKernel p s
  let U := relativePropagator (H + d • B) H
  have hU : Integrable fun t ↦ f t • U t := by
    simpa only [Complex.coe_smul] using integrable_weightedPropagator
      (integrable_balancedKernel hp hs) (hH.add hd) hH
  have h1 : Integrable fun t ↦ f t • (1 : Matrix n n ℂ) :=
    (integrable_balancedKernel hp hs).smul_const _
  have h2 : ∫ t, f t • (1 : Matrix n n ℂ) = 1 := by
    rw [integral_smul_const, show ∫ t, f t = 1 from integral_balancedKernel hp hs, one_smul]
  have h3 (t : ℝ) : primitive H (d • B) t = d • primitive H B t := by
    simp only [primitive, flow, Matrix.mul_smul, Matrix.smul_mul, intervalIntegral.integral_smul]
  have h4 : balancedIntertwiner p s (H + d • B) H - 1 - Complex.I • (d • generator p s H B) =
      ∫ t, f t • (U t - 1 - Complex.I • primitive H (d • B) t) := by
    have h5 : balancedIntertwiner p s (H + d • B) H = ∫ t, f t • U t := by
      simp only [balancedIntertwiner, Complex.coe_smul, f, U]
    have h6 (t : ℝ) : f t • (U t - 1 - Complex.I • primitive H (d • B) t) =
        f t • U t - f t • (1 : Matrix n n ℂ) - Complex.I • (d • (f t • primitive H B t)) := by
      rw [h3, smul_sub, smul_sub, smul_comm (f t) Complex.I, smul_comm (f t) d]
    simp_rw [h6]
    have hi : Integrable fun t ↦ f t • U t - f t • (1 : Matrix n n ℂ) := hU.sub h1
    have hj : Integrable fun t ↦ Complex.I • (d • (f t • primitive H B t)) :=
      ((integrable_generator hp hs hH B).smul d).smul Complex.I
    rw [integral_sub hi hj,
      integral_sub hU h1, integral_smul, integral_smul, h2, h5]
    rfl
  rw [h4, moment, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_abs_balancedKernel_mul_pow hp hs 2).mul_const _)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [norm_smul, Real.norm_eq_abs, mul_pow, U] using norm_relative_sub_le hH hd t

/-- **Unitary approximation of one filtered step.** -/
theorem norm_step_sub_intertwiner_le (hp : 1 ≤ p) (hs : 0 < s) (hH : H.IsHermitian)
    (hB : B.IsHermitian) (d : ℝ) :
    ‖hermitianUnitaryPath (generator p s H B) d - balancedIntertwiner p s (H + d • B) H‖ ≤
      ((moment p s 1 ^ 2 + moment p s 2) * ‖B‖ ^ 2) * d ^ 2 := by
  let K := generator p s H B
  have hK : K.IsHermitian := generator_selfAdjoint p s hH hB
  have h := norm_sub_le (hermitianUnitaryPath K d - 1 - Complex.I • (d • K))
    (balancedIntertwiner p s (H + d • B) H - 1 - Complex.I • (d • K))
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h
  refine h.trans ((add_le_add (norm_step_sub_le hK d)
    (norm_intertwiner_sub_le hp hs hH hB d)).trans ?_)
  have h1 : ‖K‖ ≤ moment p s 1 * ‖B‖ := generator_norm_le hp hs hH B
  rw [sq_abs]
  calc _ ≤ d ^ 2 * (moment p s 1 * ‖B‖) ^ 2 + moment p s 2 * (d ^ 2 * ‖B‖ ^ 2) := by gcongr
    _ = _ := by ring

end ManyBody.SpectralFlow

end

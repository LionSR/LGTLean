/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilteredIntertwiner
import QICLean.Analysis.Exponential.ProjectedEvolution
import QICLean.ManyBody.Dynamics.HeisenbergEvolution

/-!
# A linear approximation to a relative evolution

To transport a spectral subspace from a Hamiltonian `G` to a nearby
Hamiltonian `H`, consider the relative evolution `R(t) = exp(itH) exp(-itG)`.
The derivative is `i τ_t(H-G) R(t)`. Replacing the last factor by the
identity costs a quadratic error. The first factor can at the same time
be approximated by a sum of local operators.

The argument is the elementary Duhamel estimate. Its role in spectral
transport is related to Bachmann, Michalakis, Nachtergaele and Sims,
arXiv:1102.0842, Proposition 2.4.
-/

open Matrix MatrixEvolution ManyBody MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {n : Type*} [Fintype n] [DecidableEq n] {H G : Matrix n n ℂ}

@[simp] theorem relativePropagator_zero (H G : Matrix n n ℂ) :
    relativePropagator H G 0 = 1 := by simp [relativePropagator]

theorem norm_relativePropagator_sub_one_le (hH : H.IsHermitian) (hG : G.IsHermitian) (t : ℝ) :
    ‖relativePropagator H G t - 1‖ ≤ ‖H - G‖ * |t| := by
  have he : relativePropagator H G t - 1 =
      (hermitianUnitaryPath H t - hermitianUnitaryPath G t) * hermitianUnitaryPath G (-t) := by
    rw [sub_mul, hermitianUnitaryPath_mul_neg]
    rfl
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (CStarRing.norm_le_one_of_mem_unitary (hermitianUnitaryPath_mem_unitary hG _))).trans
      (norm_hermitianUnitaryPath_sub_le hH hG _)

/-- The error in the first variation, with a simultaneous approximation
of its integrand on the time interval of interest. -/
theorem norm_relativePropagator_sub_linear_le
    (hH : H.IsHermitian) (hG : G.IsHermitian) {T ε : ℝ} (hε : 0 ≤ ε)
    {F : ℝ → Matrix n n ℂ} (hF : Continuous F)
    (happ : ∀ s, |s| ≤ T → ‖heisenbergEvolution H s (H - G) - F s‖ ≤ ε)
    {t : ℝ} (ht : |t| ≤ T) :
    ‖relativePropagator H G t - (1 + Complex.I • (∫ s in (0 : ℝ)..t, F s))‖ ≤
      (‖H - G‖ ^ 2 * T + ε) * T := by
  let R := relativePropagator H G
  let B := fun s ↦ heisenbergEvolution H s (H - G)
  let f := fun u : ℝ ↦ R u - Complex.I • (∫ s in (0 : ℝ)..u, F s)
  have hd (s : ℝ) :
      HasDerivAt f ((Complex.I • B s) * R s - Complex.I • F s) s := by
    exact (hasDerivAt_hermitianUnitaryPath_mul_neg H G s).sub
      ((intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 s)
        hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_smul Complex.I)
  have hT : 0 ≤ T := (abs_nonneg _).trans ht
  have hb (s : ℝ) (hs : s ∈ Set.uIcc 0 t) : ‖deriv f s‖ ≤ ‖H - G‖ ^ 2 * T + ε := by
    have hs' : |s| ≤ T := by
      have := Set.abs_sub_left_of_mem_uIcc hs
      simp only [sub_zero] at this
      exact this.trans ht
    rw [(hd s).deriv, smul_mul_assoc, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
    rw [show B s * R s - F s = B s * (R s - 1) + (B s - F s) by
      rw [mul_sub, mul_one]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ (happ s hs'))
    have hR : ‖R s - 1‖ ≤ ‖H - G‖ * T :=
      (norm_relativePropagator_sub_one_le hH hG s).trans
        (mul_le_mul_of_nonneg_left hs' (norm_nonneg _))
    apply (norm_mul_le _ _).trans
    rw [show ‖B s‖ = ‖H - G‖ from norm_heisenbergEvolution hH s _, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hR (norm_nonneg _)
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hd s).differentiableAt) hb (convex_uIcc (𝕜 := ℝ) 0 t)
      Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [f, R, intervalIntegral.integral_same, smul_zero, sub_zero, relativePropagator_zero,
    Real.norm_eq_abs] at he
  rw [add_comm, ← sub_sub]
  exact he.trans (mul_le_mul_of_nonneg_left ht (by positivity))

/-- The same argument for one exponential avoids an exponential in the
norm of the generator. -/
theorem norm_hermitianUnitaryPath_sub_linear_le (hH : H.IsHermitian) :
    ‖hermitianUnitaryPath H 1 - (1 + Complex.I • H)‖ ≤ ‖H‖ ^ 2 := by
  have h0 : (0 : Matrix n n ℂ).IsHermitian := isHermitian_zero
  have he := norm_relativePropagator_sub_linear_le h0 hH (T := 1) (ε := 0)
    le_rfl (F := fun _ ↦ -H) continuous_const (fun t _ ↦ by
      simp [heisenbergEvolution, hermitianUnitaryPath]) (t := -1) (by simp)
  simpa [relativePropagator, hermitianUnitaryPath, intervalIntegral.integral_const] using he

end LGT

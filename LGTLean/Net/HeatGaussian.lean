/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatMomentum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian integrals with a phase on `ℝ^D`

For `r > 0` and `x ∈ ℝ^D`, with `|k|² = ∑ i, k i ^ 2` (`LGT.momentumSq`),

`∫ e^{-r |k|²} e^{i x·k} dk = (π / r)^{D/2} e^{-|x|² / (4 r)}`.

This is the comparison integral for the heat kernels of `LGTLean/Net/HeatKernel.lean`. It is a case
of Mathlib's Gaussian integral with a complex linear term.

## Main definitions

* `LGT.gaussianVolume D r = (π / r)^{D/2}`, `LGT.heatPhase x k = e^{i x·k}`.

## Main results

* `LGT.integral_gaussian_phase`: the formula above.
* `LGT.integral_momentum_gaussian`: the case `x = 0`.
-/

open Finset Real Filter MeasureTheory

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ}

/-- The value `(π / r)^{D/2}` of the integral `∫ e^{-r |k|²} dk` over `ℝ^D`, for `r > 0`. -/
def gaussianVolume (D : ℕ) (r : ℝ) := (π / r) ^ ((D : ℝ) / 2)

/-- The phase `e^{i x·k}` for a position `x` and a momentum `k` in `ℝ^D`. -/
def heatPhase (x k : Fin D → ℝ) : ℂ :=
  Complex.exp (∑ i, Complex.I * (x i : ℂ) * (k i : ℂ))

@[simp] theorem norm_heatPhase (x k : Fin D → ℝ) : ‖heatPhase x k‖ = 1 := by
  simp [heatPhase, Complex.norm_exp, Complex.re_sum]

@[fun_prop] theorem continuous_heatPhase (x : Fin D → ℝ) : Continuous (heatPhase x) := by
  unfold heatPhase
  fun_prop

theorem gaussianVolume_pos {r : ℝ} (hr : 0 < r) : 0 < gaussianVolume D r := by
  unfold gaussianVolume
  positivity

/-- `(π / (c r))^{D/2} = (π / r)^{D/2} / c^{D/2}` for `r, c > 0`. -/
theorem gaussianVolume_scale {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    gaussianVolume D (c * r) = gaussianVolume D r / c ^ ((D : ℝ) / 2) := by
  rw [gaussianVolume, gaussianVolume, mul_comm c, ← div_div,
    Real.div_rpow (by positivity) hc.le]

private theorem gaussian_phase_eq (r : ℝ) (x k : Fin D → ℝ) :
    (exp (-(r * momentumSq k)) : ℂ) * heatPhase x k =
      Complex.exp (-(r : ℂ) * ∑ i, (k i : ℂ) ^ 2 +
        ∑ i, Complex.I * (x i : ℂ) * (k i : ℂ)) := by
  simp only [heatPhase, Complex.ofReal_exp, momentumSq, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.exp_add, neg_mul]

/-- The function `k ↦ e^{-r |k|²} e^{i x·k}` is integrable on `ℝ^D` for `r > 0`. -/
theorem integrable_gaussian_phase {r : ℝ} (hr : 0 < r) (x : Fin D → ℝ) :
    Integrable fun k ↦ (exp (-(r * momentumSq k)) : ℂ) * heatPhase x k := by
  simp_rw [gaussian_phase_eq]
  exact GaussianFourier.integrable_cexp_neg_mul_sum_add
    (b := (r : ℂ)) (by simpa) (fun i ↦ Complex.I * (x i : ℂ))

/-- `∫ e^{-r |k|²} e^{i x·k} dk = (π / r)^{D/2} e^{-|x|² / (4 r)}` for `r > 0`. -/
theorem integral_gaussian_phase {r : ℝ} (hr : 0 < r) (x : Fin D → ℝ) :
    (∫ k, (exp (-(r * momentumSq k)) : ℂ) * heatPhase x k) =
      (gaussianVolume D r : ℂ) * (exp (-momentumSq x / (4 * r)) : ℂ) := by
  simp_rw [gaussian_phase_eq]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add (b := (r : ℂ)) (by simpa)
    (fun i ↦ Complex.I * (x i : ℂ)), Fintype.card_fin, gaussianVolume,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
  simp only [momentumSq, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, mul_pow,
    Complex.I_sq, neg_one_mul, sum_neg_distrib]

/-- The function `k ↦ e^{-r |k|²}` is integrable on `ℝ^D` for `r > 0`. -/
theorem integrable_momentum_gaussian {r : ℝ} (hr : 0 < r) :
    Integrable fun k : Fin D → ℝ ↦ exp (-(r * momentumSq k)) := by
  simpa only [norm_mul, norm_heatPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _)] using (integrable_gaussian_phase hr (0 : Fin D → ℝ)).norm

/-- `∫ e^{-r |k|²} dk = (π / r)^{D/2}` for `r > 0`. -/
theorem integral_momentum_gaussian {r : ℝ} (hr : 0 < r) :
    (∫ k : Fin D → ℝ, exp (-(r * momentumSq k))) = gaussianVolume D r := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [heatPhase, momentumSq] using integral_gaussian_phase hr (0 : Fin D → ℝ)

end LGT

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ExponentialSeries
import LGTLean.Reduction.BlochLimit

/-!
# Joint analytic continuation up to the exponential decay rate

The full open strip corresponds to the dual norm of the maximum
norm on the lattice. In particular convergence of power series holds
on a neighbourhood in all momentum variables at once. This Fourier
analysis belongs in QICLean.
-/

open Finset ManyBody

noncomputable section

namespace LGT

variable {D : ℕ} {s : (Fin D → ℤ) → ℂ} {C c : ℝ}

/-- Exponential decay gives joint analyticity on the full open strip. -/
theorem analyticOnNhd_latticeSum (hC : 0 ≤ C)
    (hs : ∀ z, ‖s z‖ ≤ C * Real.exp (-(c * intNorm z))) :
    AnalyticOnNhd ℂ (latticeSum s) (momentumStrip c) := by
  intro k hk
  let b := ∑ μ, |(k μ).im|
  have hb : b < c := hk
  let r := (c - b) / 2 / (D + 1)
  have hr : 0 < r := by
    have := sub_pos.mpr hb
    unfold r
    positivity
  have hd : r * D ≤ (c - b) / 2 := by
    calc
      _ ≤ r * (D + 1) := by gcongr; linarith
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let L (z : Fin D → ℤ) := Complex.I • intPairingCLM z
  have he : latticeSum s = fun y ↦ ∑' z, Complex.exp (L z y) * s z := by
    funext y
    simp [latticeSum, L, intPairingCLM_apply]
  rw [he]
  refine analyticAt_tsum_exp_linear L s k hr ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_)
    ((summable_exp_neg_intNorm (D := D) (half_pos (sub_pos.mpr hb))).mul_left C)
  simp only [L, smul_apply, smul_eq_mul, intPairingCLM_apply,
    norm_smul, Complex.norm_I, one_mul, norm_mul]
  have h1 := mul_le_mul_of_nonneg_left (norm_intPairingCLM_le z) hr.le
  rw [← mul_assoc] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hd (intNorm_nonneg z))
  refine (mul_le_mul (mul_le_mul (norm_exp_intPairing_le (k := k) (r := b) le_rfl z)
    (hs z) (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_le_exp.mpr h2)
      (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [mul_left_comm (Real.exp _) C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end LGT

end

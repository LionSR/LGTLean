/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The Gaussian factor in the modular relation of the theta function

The norm of the periodic Gaussian states of compact QED is a Riemann theta function
`θ(z|Ω) = Σ_N e^{2πi (z·N + N·Ω·N / 2)}`, and its expansion at weak coupling is read off from the
relation between `θ(z|Ω)` and `θ(Ω⁻¹ z|-Ω⁻¹)`. The Gaussian factor of this relation is
`e^{-iπ z·Ω⁻¹·z}`; in one variable it is Mathlib's `jacobiTheta₂_functional_equation`.

**Local fix (Gaussian factor):** the source prints `e^{-iπ z·Ω·z}`. In one variable at `Ω = i` this
fails for every real `z ≠ 0` (`LGT.CompactQED.theta_ne_printed`). See
`docs/paper-gaps/bezc20_theta_modular.tex`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 264–274.

## Main results

* `LGT.CompactQED.theta_div_I_ne_zero` — `θ(x / i | i)` is positive for real `x`.
* `LGT.CompactQED.theta_ne_printed` — the printed relation fails.
-/

open Complex Real

namespace LGT

namespace CompactQED

/-- The theta function `θ(x / i | i) = Σ_n e^{2π n x - π n²}` is a sum of positive numbers. -/
theorem theta_div_I_ne_zero (x : ℝ) : jacobiTheta₂ (x / I) I ≠ 0 := by
  have h := hasSum_jacobiTheta₂_term (x / I) (τ := I) (by simp)
  have ht : ∀ n : ℤ, jacobiTheta₂_term n (x / I) I =
      ((Real.exp (2 * π * n * x - π * n ^ 2) : ℝ) : ℂ) := fun n ↦ by
    rw [jacobiTheta₂_term, ofReal_exp]
    congr 1
    push_cast
    field_simp
    rw [I_sq]
    ring
  simp only [ht] at h
  have hre := Complex.hasSum_re h
  simp only [ofReal_re] at hre
  intro h0
  rw [h0, zero_re] at hre
  exact (hre.summable.tsum_pos (fun n ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne' hre.tsum_eq

/-- **The printed modular relation fails** at `Ω = i` for every real `z ≠ 0`: with the factor
`e^{-iπ z Ω z}` in place of `e^{-iπ z Ω⁻¹ z}` its two sides differ by the factor `e^{2π z²}`.
Source: arXiv:2006.10038v2, lines 271–273. -/
theorem theta_ne_printed {x : ℝ} (hx : x ≠ 0) :
    jacobiTheta₂ x I ≠ 1 / (-I * I) ^ (1 / 2 : ℂ) * cexp (-I * π * (x * I * x)) *
      jacobiTheta₂ (x / I) (-1 / I) := by
  have hI : (-1 : ℂ) / I = I := by rw [div_I]; ring
  have h1 : (-I * I : ℂ) = 1 := by rw [neg_mul, I_mul_I, neg_neg]
  rw [jacobiTheta₂_functional_equation, hI, h1, one_cpow, div_one, one_mul, one_mul]
  intro h
  have h2 := mul_right_cancel₀ (theta_div_I_ne_zero x) h
  have e1 : -π * I * (x : ℂ) ^ 2 / I = ((-(π * x ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
  have e2 : -I * π * (x * I * x) = ((π * x ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(π : ℂ) * x ^ 2) * I_sq
  rw [e1, e2, ← ofReal_exp, ← ofReal_exp, ofReal_inj, Real.exp_eq_exp] at h2
  have : 0 < π * x ^ 2 := by positivity
  linarith

end CompactQED

end LGT

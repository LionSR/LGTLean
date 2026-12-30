/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.AdaptiveBuffer

/-!
# Logarithmic buffers for polynomial precision

If the prefactor divided by the target error grows only polynomially
with size, the required width grows at most like log L times log log L.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Real
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SpectralFilter

variable {x y a B C ε : ℝ}

theorem logScale_mul_le (hx : 0 ≤ x) (hy : 0 ≤ y) :
    logScale (x * y) ≤ logScale x * logScale y := by
  have h := Real.log_le_log (show 0 < 1 + x * y by positivity)
    (show 1 + x * y ≤ (1 + x) * (1 + y) by linarith)
  rw [Real.log_mul (by positivity) (by positivity)] at h
  unfold logScale
  linarith only [h, mul_nonneg (Real.log_nonneg (by linarith : 1 ≤ 1 + x))
    (Real.log_nonneg (by linarith : 1 ≤ 1 + y))]

/-- Coefficient in the width bound for B/ε ≤ C(1+x)^k. -/
def bufferFactor (C a : ℝ) (k : ℕ) : ℝ :=
  let u := (max 0 (Real.log C) + k) / a
  1 + 4 * u * logScale u

theorem bufferFactor_pos (ha : 0 < a) (C : ℝ) (k : ℕ) : 0 < bufferFactor C a k := by
  have := logScale_pos (by positivity : 0 ≤ (max 0 (Real.log C) + k) / a)
  unfold bufferFactor
  positivity

theorem adaptiveBuffer_poly (ha : 0 < a) (hB : 0 < B) (hε : 0 < ε)
    (hx : 0 ≤ x) {k : ℕ} (h : B / ε ≤ C * (1 + x) ^ k) :
    (adaptiveBuffer B a ε : ℝ) ≤ bufferFactor C a k * logScale x * logScale (logScale x) := by
  let u := (max 0 (Real.log C) + k) / a
  let v := max 0 (Real.log (B / ε)) / a
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hc : 0 < C := pos_of_mul_pos_left ((div_pos hB hε).trans_le h) (by positivity)
  have hl := one_le_logScale hx
  have h1 : v ≤ u * logScale x := by
    unfold v u
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (max_le (by positivity) ?_) ha.le
    have hlog := Real.log_le_log (div_pos hB hε) h
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at hlog
    have h0 := mul_le_mul_of_nonneg_left hl (le_max_left 0 (Real.log C))
    unfold logScale at *
    linarith only [hlog, h0, le_max_right 0 (Real.log C), Nat.cast_nonneg (α := ℝ) k]
  have h2 := (logScale_mono hv h1).trans (logScale_mul_le hu (by positivity))
  have h3 := one_le_logScale (show 0 ≤ logScale x by positivity)
  have h4 := logScale_pos hv
  refine (adaptiveBuffer_le B ε ha).trans ((add_le_add (one_le_mul_of_one_le_of_one_le hl h3)
    (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
      h2 h4.le (by positivity))).trans_eq ?_)
  change _ = (1 + 4 * u * logScale u) * logScale x * logScale (logScale x)
  ring

/-- For every positive slope, the double logarithm bound eventually fits. -/
theorem log_product_sublinear (hC : 0 ≤ C) (ha : 0 < a) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → C * logScale L * logScale (logScale L) ≤ a * L := by
  let b := a / 2
  have hb : 0 < b := half_pos ha
  obtain ⟨L₀, h0⟩ := exists_nat_gt (logCost (2 * C) b 2 / b)
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have h1 := (div_lt_iff₀ hb).1 (h0.trans_le (Nat.cast_le (α := ℝ) |>.2 hL))
  have hl := one_le_logScale (Nat.cast_nonneg (α := ℝ) L)
  have h2 : logScale (logScale L) ≤ 2 * logScale L := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + logScale L)
    change 1 + Real.log _ ≤ _
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * logScale L)).trans ?_
  have h3 := logScale_pow_le (by positivity : 0 ≤ 2 * C) hb 2 (Nat.cast_nonneg L)
  unfold b at *
  linarith only [h1, h3]

end SpectralFilter

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Adaptive

/-!
# Explicit inversion of the almost exponential bound

A buffer of order `log X log log X` suffices to make an almost exponential smaller than
`1/X`. We avoid the Lambert W function and cover small volumes as well.

This belongs with the spectral filters in QICLean once their interface settles.
-/

noncomputable section

namespace SpectralFilter

variable {x B a ε : ℝ} {r : ℕ}

/-- A right inverse estimate, valid down to zero. -/
theorem le_nearLinear_mul_logScale (hx : 0 ≤ x) : x ≤ nearLinear (4 * x * logScale x) := by
  have h1 : logScale x ≤ 1 + x := by
    unfold logScale
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)]
  have h2 : 1 + 4 * x * logScale x ≤ (1 + x) ^ 4 := by
    calc 1 + 4 * x * logScale x ≤ 1 + 4 * x * (1 + x) := by gcongr
      _ = (1 + 2 * x) ^ 2 := by ring
      _ ≤ ((1 + x) ^ 2) ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  have h3 := logScale_pos hx
  have h4 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h4
  have h5 : logScale (4 * x * logScale x) ≤ 4 * logScale x := by
    unfold logScale at *
    norm_num at h4
    linarith
  rw [nearLinear, le_div_iff₀ (logScale_pos (by positivity))]
  exact (mul_le_mul_of_nonneg_left h5 hx).trans_eq (by ring)

/-- Radius for a target error, always at least one. With `x = log(B/ε) / a ≥ 0`,
this is at most `1 + 4 x (1 + log(1+x))`. -/
def adaptiveBuffer (B a ε : ℝ) : ℕ :=
  let x := max 0 (Real.log (B / ε)) / a
  max 1 ⌈4 * x * logScale x⌉₊

theorem adaptiveBuffer_pos (B a ε : ℝ) : 1 ≤ adaptiveBuffer B a ε := le_max_left ..

theorem adaptiveBuffer_le (B ε : ℝ) (ha : 0 < a) :
    let x := max 0 (Real.log (B / ε)) / a
    (adaptiveBuffer B a ε : ℝ) ≤ 1 + 4 * x * logScale x := by
  let x := max 0 (Real.log (B / ε)) / a
  have hx : 0 ≤ x := div_nonneg (le_max_left ..) ha.le
  have := logScale_pos hx
  change (↑(max 1 ⌈4 * x * logScale x⌉₊) : ℝ) ≤ 1 + 4 * x * logScale x
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (le_add_of_nonneg_right (by positivity))
    ((Nat.ceil_lt_add_one (by positivity)).le.trans_eq (add_comm ..))

theorem adaptiveBuffer_spec (hB : 0 < B) (ha : 0 < a) (hε : 0 < ε)
    (hr : adaptiveBuffer B a ε ≤ r) : B * Real.exp (-(a * nearLinear r)) ≤ ε := by
  let x := max 0 (Real.log (B / ε)) / a
  have hx : 0 ≤ x := div_nonneg (le_max_left ..) ha.le
  have := logScale_pos hx
  have h1 : 4 * x * logScale x ≤ r := Nat.ceil_le.1 ((le_max_right ..).trans hr)
  have h2 : x ≤ nearLinear r := (le_nearLinear_mul_logScale hx).trans
    (nearLinear_mono (by positivity) h1)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm ε,
    ← div_le_iff₀ hε, ← Real.log_le_iff_le_exp (by positivity), mul_comm]
  exact (le_max_right ..).trans ((div_le_iff₀ ha).1 h2)

end SpectralFilter

end

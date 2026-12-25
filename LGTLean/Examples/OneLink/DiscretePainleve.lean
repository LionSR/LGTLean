/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.LargeN

/-!
# Two recurrences in `N` for the charge-`q` one-link function

For the function `H_N` of arXiv:2008.00773, equation `Hfunct1`, as a series in `t = (N h / 2)²`,
and `θ = t d/dt`, put
`v_n = n / (n + q) · H_{n+1} H_{n-1} / H_n²` (`LGT.OneLink.vSeries`) and
`β_n = θ log (H_{n+1} / H_n)` (`LGT.OneLink.betaSeries`). The Toda equation reads
`θ β_n = t (v_{n+1} - v_n)`, `θ v_n = v_n (β_n - β_{n-1})`. For `q ≥ 1` this file derives from it

* `v_n (n + q + β_n + β_{n-1}) = n` (`LGT.OneLink.vSeries_mul`),
* `t (1 - v_n) (1 - v_{n+1}) = β_n (β_n + q)` (`LGT.OneLink.one_sub_vSeries_mul`).

They involve no derivative, so that the large-`N` limit at a fixed coupling is an algebraic
problem; see `LGTLean.Examples.OneLink.FixedCoupling`. The recurrences are not in the source; they
are of the type of the discrete Painlevé equations for generalized Charlier polynomials.
-/

open Finset PowerSeries

open scoped Nat

namespace LGT.OneLink

/-- `β_n = θ log (H_{n+1} / H_n)`. -/
noncomputable def betaSeries (n q : ℕ) : ℝ⟦X⟧ :=
  theta (logOf (seriesHt (n + 1) q)) - theta (logOf (seriesHt n q))

/-- `v_n = n / (n + q) · H_{n+1} H_{n-1} / H_n²`. -/
noncomputable def vSeries (n q : ℕ) : ℝ⟦X⟧ := C ((n : ℝ) / (n + q)) * secondRatio n q

theorem seriesHt_zero (q : ℕ) : seriesHt 0 q = 1 := by
  ext r
  rw [seriesHt, coeff_mk, coeff_one]
  split_ifs with h
  · subst h; simp [coeffB_zero]
  · have : piAntidiag (univ : Finset (Fin 0)) r = ∅ := by
      ext k; simp [mem_piAntidiag, Ne.symm h]
    rw [coeffB, this, sum_empty, zero_div]

@[simp]
theorem vSeries_zero (q : ℕ) : vSeries 0 q = 0 := by simp [vSeries]

theorem constantCoeff_vSeries (n q : ℕ) :
    constantCoeff (vSeries n q) = (n : ℝ) / (n + q) := by
  rw [vSeries, map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply,
    coeff_zero_secondRatio, mul_one]

/-- The Toda equation as `θ² log H_n = t v_n`. -/
theorem theta_theta_logOf (n q : ℕ) :
    theta (theta (logOf (seriesHt n q))) = X * vSeries n q := by
  ext k
  rw [coeff_theta, coeff_theta]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, vSeries, coeff_C_mul]
    cases n with
    | zero =>
      have h1 := theta_logOf (constantCoeff_seriesHt 0 q)
      rw [seriesHt_zero, one_mul, Derivation.map_one_eq_zero] at h1
      have h2 := congrArg (coeff (k + 1)) h1
      rw [coeff_theta, map_zero] at h2
      rw [seriesHt_zero, h2]
      simp
    | succ n =>
      rw [← logCoeff_succ, logCoeff]
      push_cast
      ring

theorem theta_betaSeries (n q : ℕ) :
    theta (betaSeries n q) = X * (vSeries (n + 1) q - vSeries n q) := by
  rw [betaSeries, map_sub, theta_theta_logOf, theta_theta_logOf]
  ring

theorem theta_vSeries_succ (n q : ℕ) :
    theta (vSeries (n + 1) q) =
      vSeries (n + 1) q * (betaSeries (n + 1) q - betaSeries n q) := by
  have h : theta (secondRatio (n + 1) q) =
      (betaSeries (n + 1) q - betaSeries n q) * secondRatio (n + 1) q := by
    ext k
    rw [coeff_theta, coeff_secondRatio, coeff_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [betaSeries, map_sub, coeff_theta, logCoeff, Nat.add_sub_cancel]
    ring
  rw [vSeries, ← smul_eq_C_mul, Derivation.map_smul, h, smul_eq_C_mul, smul_eq_C_mul]
  ring

/-- The Bessel equation `θ² H_1 + q θ H_1 = t H_1`. -/
theorem seriesHt_one_ode (q : ℕ) :
    theta (theta (seriesHt 1 q)) + C (q : ℝ) * theta (seriesHt 1 q) = X * seriesHt 1 q := by
  have hJ : theta (theta (bessel q)) + C (q : ℝ) * theta (bessel q) = X * bessel q := by
    have h1 : theta (bessel q) = X * bessel (q + 1) := by rw [theta_apply, derivative_bessel]
    have h2 := bessel_sub_one ((q : ℤ) + 1)
    rw [add_sub_cancel_right, smul_eq_C_mul] at h2
    have h3 : theta (X * bessel ((q : ℤ) + 1)) =
        X * (bessel (q + 1) + theta (bessel (q + 1))) := by
      simp only [theta_apply, Derivation.leibniz, derivative_X, smul_eq_mul]
      ring
    rw [h1, h3]
    push_cast at h2
    rw [map_add, map_one] at h2
    linear_combination -X * h2
  have h4 : bessel q = C (coeffA 1 q) * seriesHt 1 q := by
    rw [← toeplitz_eq, toeplitz, Matrix.det_unique]
    simp
  have hC (a : ℝ) (f : ℝ⟦X⟧) : theta (C a * f) = C a * theta f := by
    rw [← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul]
  rw [h4, hC, hC] at hJ
  have h5 : (C (coeffA 1 q) : ℝ⟦X⟧) ≠ 0 := by simpa using coeffA_ne_zero 1 q
  apply mul_left_cancel₀ h5
  linear_combination hJ

private theorem recurrences {q : ℕ} (hq : 0 < q) (n : ℕ) :
    vSeries (n + 1) q * (C ((n + 1 : ℝ) + q) + betaSeries (n + 1) q + betaSeries n q) =
        C (n + 1 : ℝ) ∧
      X * ((1 - vSeries n q) * (1 - vSeries (n + 1) q)) =
        betaSeries n q * (betaSeries n q + C (q : ℝ)) := by
  have hne (n : ℕ) : (1 - vSeries n q) ≠ 0 := by
    intro h
    have h1 := congrArg constantCoeff h
    rw [map_sub, map_one, constantCoeff_vSeries, map_zero] at h1
    have h2 : (0 : ℝ) < n + q := by positivity
    have h3 : (0 : ℝ) < q := by positivity
    field_simp at h1
    linarith
  have hC (a : ℝ) : theta (C a) = 0 := by simp [theta_apply]
  have hX : theta (X : ℝ⟦X⟧) = X := by simp [theta_apply]
  -- the step from the second relation at `n` to the first at `n + 1`
  have step (n : ℕ) (v b' : ℝ⟦X⟧) (hv : v = vSeries n q)
      (hv' : theta v = v * (betaSeries n q - b'))
      (hx : v * (C ((n : ℝ) + q) + betaSeries n q + b') = C (n : ℝ))
      (hy : X * ((1 - vSeries n q) * (1 - vSeries (n + 1) q)) =
        betaSeries n q * (betaSeries n q + C (q : ℝ))) :
      vSeries (n + 1) q * (C ((n + 1 : ℝ) + q) + betaSeries (n + 1) q + betaSeries n q) =
        C (n + 1 : ℝ) := by
    subst hv
    have h1 := congrArg theta hy
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, map_add, Derivation.map_one_eq_zero, hC,
      hX, hv', theta_betaSeries, theta_vSeries_succ] at h1
    apply mul_left_cancel₀ (hne n)
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    simp only [map_add, map_one] at hx ⊢
    linear_combination -h1 + hy + X * (1 - vSeries (n + 1) q) * hx
  induction n with
  | zero =>
    have hy : X * ((1 - vSeries 0 q) * (1 - vSeries (0 + 1) q)) =
        betaSeries 0 q * (betaSeries 0 q + C (q : ℝ)) := by
      have h1 := theta_betaSeries 0 q
      have hb : seriesHt 1 q * betaSeries 0 q = theta (seriesHt 1 q) := by
        have h2 := theta_logOf (constantCoeff_seriesHt 0 q)
        rw [seriesHt_zero, one_mul, Derivation.map_one_eq_zero] at h2
        rw [betaSeries, seriesHt_zero, h2, sub_zero, zero_add,
          theta_logOf (constantCoeff_seriesHt 1 q)]
      have h2 := congrArg theta hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
      have h3 := seriesHt_one_ode q
      have h4 : seriesHt 1 q ≠ 0 := by
        intro h
        have := constantCoeff_seriesHt 1 q
        rw [h, map_zero] at this
        exact zero_ne_one this
      rw [vSeries_zero] at h1 ⊢
      apply mul_left_cancel₀ h4
      linear_combination -seriesHt 1 q * h1 + h2 - h3 + (betaSeries 0 q + C (q : ℝ)) * hb
    exact ⟨step 0 0 (betaSeries 0 q) (vSeries_zero q).symm (by simp) (by simp) hy, hy⟩
  | succ n ih =>
    obtain ⟨hx, hy⟩ := ih
    have h1 : X * ((1 - vSeries (n + 1) q) * (1 - vSeries (n + 1 + 1) q)) =
        betaSeries (n + 1) q * (betaSeries (n + 1) q + C (q : ℝ)) := by
      have hv : vSeries (n + 1) q ≠ 0 := by
        intro h
        rw [h, zero_mul] at hx
        have := congrArg constantCoeff hx
        rw [map_zero, constantCoeff_C] at this
        have h0 : (0 : ℝ) < n + 1 := by positivity
        linarith
      have hx' := congrArg theta hx
      have hP := theta_betaSeries n q
      have hP' := theta_betaSeries (n + 1) q
      have hV := theta_vSeries_succ n q
      simp only [Derivation.leibniz, smul_eq_mul, map_add, hC, zero_add, hP, hP', hV] at hx'
      apply mul_left_cancel₀ hv
      simp only [map_add, map_one] at hx hx'
      linear_combination vSeries (n + 1) q * hy - (1 - vSeries (n + 1) q) * hx' -
        (betaSeries (n + 1) q - betaSeries n q) * vSeries (n + 1) q * hx
    refine ⟨step (n + 1) _ (betaSeries n q) rfl (theta_vSeries_succ n q) ?_ h1, h1⟩
    push_cast
    exact hx

/-- `v_n (n + q + β_n + β_{n-1}) = n`, for `n ≥ 1` and `q ≥ 1`. -/
theorem vSeries_mul {q : ℕ} (hq : 0 < q) (n : ℕ) :
    vSeries (n + 1) q * (C ((n + 1 : ℝ) + q) + betaSeries (n + 1) q + betaSeries n q) =
      C (n + 1 : ℝ) := (recurrences hq n).1

/-- `t (1 - v_n) (1 - v_{n+1}) = β_n (β_n + q)`, for `q ≥ 1`. -/
theorem one_sub_vSeries_mul {q : ℕ} (hq : 0 < q) (n : ℕ) :
    X * ((1 - vSeries n q) * (1 - vSeries (n + 1) q)) =
      betaSeries n q * (betaSeries n q + C (q : ℝ)) := (recurrences hq n).2

end LGT.OneLink

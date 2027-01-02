/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.DiscretePainleve
import LGTLean.Examples.OneLink.PartitionSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The one-link function as a function of a real coupling

The one-link integral `H_N(h, q)` of `SU(N)`, with a source `h` and a power `q` of the
determinant, is a power series `LGT.OneLink.seriesHt N q` in `t = (N h / 2)²`. It converges
everywhere, so `H_N` is a function of the real variable `t` (`LGT.OneLink.realH`), and `H_N ≥ 1`
for `t ≥ 0`.

Put `θ = t d/dt` and

* `β_n = θ log (H_{n+1} / H_n)` (`LGT.OneLink.realBeta`),
* `v_n = n / (n + q) · H_{n+1} H_{n-1} / H_n²` (`LGT.OneLink.realV`).

The formal identities of `LGTLean.Examples.OneLink.DiscretePainleve` become identities of functions
for `t ≥ 0`: the Toda equation `(θ log H_n)' = v_n`, and for `q ≥ 1` the recurrences
`v_n (n + q + β_n + β_{n-1}) = n`, `n ≥ 1`, and `t (1 - v_n) (1 - v_{n+1}) = β_n (β_n + q)`. They
imply `β_n ≥ 0` and `0 ≤ v_n < 1` for `q ≥ 1`.

## Main definitions

* `LGT.OneLink.entire`: the ring of the power series that converge absolutely everywhere.
  `LGT.OneLink.evalR`: the value of a power series at a point.

## Main results

* `LGT.OneLink.hasDerivAt_realR`, `LGT.OneLink.realV_mul`, `LGT.OneLink.one_sub_realV_mul`: the
  three identities.
* `LGT.OneLink.realBeta_nonneg`, `LGT.OneLink.realV_lt_one`: the signs.
-/

open Finset PowerSeries

open scoped Nat Topology

namespace LGT.OneLink

/-! ### Everywhere convergent power series -/

/-- The subring of power series that converge absolutely everywhere. -/
def entire : Subring ℝ⟦X⟧ where
  carrier := {f | ∀ t : ℝ, Summable fun n ↦ ‖coeff n f * t ^ n‖}
  zero_mem' t := by simp [summable_zero]
  one_mem' t := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    have : m ≠ 0 := by simpa using hm
    simp [coeff_one, this]
  add_mem' {f g} hf hg t := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ((hf t).add (hg t))
    rw [map_add, add_mul]
    exact norm_add_le _ _
  neg_mem' {f} hf t := by simpa using hf t
  mul_mem' {f g} hf hg t := by
    refine (summable_norm_sum_mul_antidiagonal_of_summable_norm (hf t) (hg t)).congr fun m ↦ ?_
    rw [coeff_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← mem_antidiagonal.mp hp, pow_add]
    ring

/-- The sum `∑_n f_n t^n` of a power series at the real number `t`. -/
noncomputable def evalR (f : ℝ⟦X⟧) (t : ℝ) : ℝ := ∑' n, coeff n f * t ^ n

variable {f g : ℝ⟦X⟧}

theorem evalR_add (hf : f ∈ entire) (hg : g ∈ entire) (t : ℝ) :
    evalR (f + g) t = evalR f t + evalR g t := by
  simp only [evalR, map_add, add_mul]
  exact (hf t).of_norm.tsum_add (hg t).of_norm

theorem evalR_sub (hf : f ∈ entire) (hg : g ∈ entire) (t : ℝ) :
    evalR (f - g) t = evalR f t - evalR g t := by
  simp only [evalR, map_sub, sub_mul]
  exact (hf t).of_norm.tsum_sub (hg t).of_norm

/-- Evaluation is multiplicative on the series that converge everywhere. -/
theorem evalR_mul (hf : f ∈ entire) (hg : g ∈ entire) (t : ℝ) :
    evalR (f * g) t = evalR f t * evalR g t := by
  rw [evalR, evalR, evalR, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf t) (hg t)]
  refine tsum_congr fun m ↦ ?_
  rw [coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← mem_antidiagonal.mp hp, pow_add]
  ring

theorem C_mem_entire (c : ℝ) : C c ∈ entire := fun t ↦ by
  refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
  have : m ≠ 0 := by simpa using hm
  simp [coeff_C, this]

theorem X_mem_entire : X ∈ entire := fun t ↦ by
  refine summable_of_ne_finset_zero (s := {1}) fun m hm ↦ ?_
  have : m ≠ 1 := by simpa using hm
  simp [coeff_X, this]

theorem evalR_C (c t : ℝ) : evalR (C c) t = c := by
  rw [evalR, tsum_eq_single 0 fun m hm ↦ by simp [coeff_C, hm]]
  simp

theorem evalR_X (t : ℝ) : evalR X t = t := by
  rw [evalR, tsum_eq_single 1 fun m hm ↦ by simp [coeff_X, hm]]
  simp

private theorem deriv_term_le (hf : f ∈ entire) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ ‖coeff n f‖ * (n * R ^ (n - 1)) := by
  have h := hf (2 * (R + 1))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (R + 1)), mul_pow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    (norm_nonneg _)
  · exact_mod_cast Nat.lt_two_pow_self.le
  · calc R ^ (n - 1) ≤ (R + 1) ^ (n - 1) := pow_le_pow_left₀ hR (by linarith) _
      _ ≤ (R + 1) ^ n := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)

/-- The formal derivative of a series that converges everywhere converges everywhere. -/
theorem derivative_mem_entire (hf : f ∈ entire) : d⁄dX f ∈ entire := fun t ↦ by
  refine ((summable_nat_add_iff 1).mpr (deriv_term_le hf (abs_nonneg t))).congr fun n ↦ ?_
  rw [coeff_derivative, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs t, Nat.add_sub_cancel,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  push_cast
  ring

theorem theta_mem_entire (hf : f ∈ entire) : theta f ∈ entire :=
  entire.mul_mem X_mem_entire (derivative_mem_entire hf)

/-- The derivative of the sum of a series that converges everywhere is the sum of its formal
derivative. -/
theorem hasDerivAt_evalR (hf : f ∈ entire) (t : ℝ) :
    HasDerivAt (evalR f) (evalR (d⁄dX f) t) t := by
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ coeff n f * y ^ n)
    (g' := fun n y ↦ coeff n f * (n * y ^ (n - 1))) (y₀ := t) (y := t)
    (deriv_term_le hf (by positivity : 0 ≤ |t| + 1)) (Metric.isOpen_ball (x := (0 : ℝ)))
    (convex_ball (0 : ℝ) (|t| + 1)).isPreconnected
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul _) (fun n y hy ↦ by
      have hy' : |y| ≤ |t| + 1 := by simpa using (mem_ball_zero_iff.mp hy).le
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs y, Real.norm_natCast]
      gcongr) (by simp) (hf t).of_norm (by simp)
  change HasDerivAt (fun z ↦ ∑' n : ℕ, coeff n f * z ^ n) _ t
  convert h using 1
  rw [((deriv_term_le hf (abs_nonneg t)).of_norm_bounded fun n ↦ by
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs t, Real.norm_natCast]).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, evalR, coeff_derivative,
    Nat.add_sub_cancel]
  exact tsum_congr fun n ↦ by push_cast; ring

/-! ### The function `H_N` -/

theorem bessel_mem_entire (ν : ℤ) : bessel ν ∈ entire := fun t ↦ by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial |t|)
  have h1 : |rfac (n + ν)| ≤ 1 := by
    rw [rfac]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
    · simp
  rw [bessel, coeff_mk, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs t, Real.norm_eq_abs (rfac _),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n ! : ℝ)⁻¹), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact mul_le_of_le_one_right (by positivity) h1

/-- The power series of `H_N` converges everywhere. -/
theorem seriesHt_mem_entire (N q : ℕ) : seriesHt N q ∈ entire := by
  have h1 : toeplitz N q ∈ entire := by
    rw [toeplitz, Matrix.det_apply]
    refine sum_mem fun σ _ ↦ ?_
    rw [Units.smul_def]
    exact zsmul_mem (prod_mem fun i _ ↦ bessel_mem_entire _) _
  have h2 : seriesHt N q = C (coeffA N q)⁻¹ * toeplitz N q := by
    rw [toeplitz_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (coeffA_ne_zero N q), map_one,
      one_mul]
  rw [h2]
  exact entire.mul_mem (C_mem_entire _) h1

/-- `H_N` as a function of the real variable `t = (N h / 2)²`. -/
noncomputable def realH (N q : ℕ) (t : ℝ) : ℝ := evalR (seriesHt N q) t

theorem dimSym_nonneg {N : ℕ} {lam : Fin N → ℕ} (h : Antitone lam) : 0 ≤ dimSym lam := by
  refine div_nonneg (mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ prod_nonneg fun j hj ↦ ?_))
    (prod_nonneg fun _ _ ↦ by positivity)
  have h1 : i < j := mem_Ioi.mp hj
  have h2 : (lam j : ℝ) ≤ lam i := by exact_mod_cast h h1.le
  have h3 : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast h1.le
  linarith

theorem coeffB_nonneg (N r q : ℕ) : 0 ≤ coeffB N r q := by
  classical
  have h1 : 0 ≤ coeffQ N r q := sum_nonneg fun lam h ↦
    mul_nonneg (dimSym_nonneg (mem_filter.mp h).2)
      (dimSym_nonneg fun _ _ hij ↦ Nat.add_le_add_right ((mem_filter.mp h).2 hij) q)
  rw [coeffQ_eq] at h1
  have h2 : 0 < ((r + q * N)! : ℝ) * coeffA N q := mul_pos (by positivity) (coeffA_pos N q)
  exact nonneg_of_mul_nonneg_right h1 h2

/-- `H_N(t) ≥ 1` for `t ≥ 0`, since the coefficients are nonnegative and the constant one is `1`. -/
theorem one_le_realH (N q : ℕ) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ realH N q t := by
  have h1 : ∀ n, 0 ≤ coeff n (seriesHt N q) * t ^ n := fun n ↦ by
    rw [seriesHt, coeff_mk]
    exact mul_nonneg (div_nonneg (coeffB_nonneg _ _ _) (by positivity)) (by positivity)
  have h2 := (seriesHt_mem_entire N q t).of_norm.le_tsum 0 fun n _ ↦ h1 n
  simp only [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, constantCoeff_seriesHt] at h2
  exact h2

theorem realH_pos (N q : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < realH N q t :=
  one_pos.trans_le (one_le_realH N q ht)

/-- `θ log H_N = t H_N'(t) / H_N(t)`, as a function of `t`. -/
noncomputable def realR (N q : ℕ) (t : ℝ) : ℝ := evalR (theta (seriesHt N q)) t / realH N q t

/-- `β_n = θ log H_{n+1} - θ log H_n`, as a function of `t`. -/
noncomputable def realBeta (n q : ℕ) (t : ℝ) : ℝ := realR (n + 1) q t - realR n q t

/-- `v_n = n / (n + q) · H_{n+1} H_{n-1} / H_n²`, as a function of `t`. -/
noncomputable def realV (n q : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) / (n + q) * (realH (n + 1) q t * realH (n - 1) q t) / realH n q t ^ 2

theorem hasDerivAt_log_realH (N q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t ↦ Real.log (realH N q t))
      (evalR (d⁄dX (seriesHt N q)) t / realH N q t) t :=
  (hasDerivAt_evalR (seriesHt_mem_entire N q) t).log (realH_pos N q ht).ne'

theorem realR_eq (N q : ℕ) (t : ℝ) :
    realR N q t = t * (evalR (d⁄dX (seriesHt N q)) t / realH N q t) := by
  rw [realR, theta_apply, evalR_mul X_mem_entire
    (derivative_mem_entire (seriesHt_mem_entire N q)), evalR_X, mul_div_assoc]

@[simp] theorem realR_zero (N q : ℕ) : realR N q 0 = 0 := by rw [realR_eq, zero_mul]

private theorem vSeries_clear (n q : ℕ) :
    vSeries n q * seriesHt n q ^ 2 =
      C ((n : ℝ) / (n + q)) * (seriesHt (n + 1) q * seriesHt (n - 1) q) := by
  have h : seriesHt n q * (seriesHt n q)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [constantCoeff_seriesHt])
  rw [vSeries, secondRatio]
  linear_combination C ((n : ℝ) / (n + q)) * (seriesHt (n + 1) q * seriesHt (n - 1) q) *
    (seriesHt n q * (seriesHt n q)⁻¹ + 1) * h

private theorem betaSeries_clear (n q : ℕ) :
    betaSeries n q * (seriesHt n q * seriesHt (n + 1) q) =
      theta (seriesHt (n + 1) q) * seriesHt n q - theta (seriesHt n q) * seriesHt (n + 1) q := by
  have h1 := theta_logOf (constantCoeff_seriesHt (n + 1) q)
  have h2 := theta_logOf (constantCoeff_seriesHt n q)
  rw [betaSeries]
  linear_combination seriesHt n q * h1 - seriesHt (n + 1) q * h2

/-- The Toda equation: `(θ log H_n)' = v_n` for `t ≥ 0`. -/
theorem hasDerivAt_realR (n q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (realR n q) (realV n q t) t := by
  have hH := seriesHt_mem_entire n q
  have h0 := (realH_pos n q ht).ne'
  have h := (hasDerivAt_evalR (theta_mem_entire hH) t).div (hasDerivAt_evalR hH t) h0
  have h1 : d⁄dX (theta (seriesHt n q)) * seriesHt n q -
      theta (seriesHt n q) * d⁄dX (seriesHt n q) =
      C ((n : ℝ) / (n + q)) * (seriesHt (n + 1) q * seriesHt (n - 1) q) := by
    rw [← vSeries_clear]
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    have h2 := theta_theta_logOf n q
    have h3 := theta_logOf (constantCoeff_seriesHt n q)
    have h4 := congrArg theta h3
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h2] at h4
    have h5 (f : ℝ⟦X⟧) : X * d⁄dX f = theta f := (theta_apply f).symm
    linear_combination seriesHt n q * h5 (theta (seriesHt n q)) -
      theta (seriesHt n q) * h5 (seriesHt n q) - seriesHt n q * h4 +
      theta (seriesHt n q) * h3
  have h2 := congrArg (evalR · t) h1
  have m1 := derivative_mem_entire (theta_mem_entire hH)
  have m2 := derivative_mem_entire hH
  have m3 := theta_mem_entire hH
  have m4 := seriesHt_mem_entire (n + 1) q
  have m5 := seriesHt_mem_entire (n - 1) q
  rw [evalR_sub (entire.mul_mem m1 hH) (entire.mul_mem m3 m2), evalR_mul m1 hH, evalR_mul m3 m2,
    evalR_mul (C_mem_entire _) (entire.mul_mem m4 m5), evalR_mul m4 m5, evalR_C] at h2
  refine h.congr_deriv ?_
  rw [h2]
  simp only [realV, realH]

/-- `β_n' = v_{n+1} - v_n` for `t ≥ 0`. -/
theorem hasDerivAt_realBeta (n q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (realBeta n q) (realV (n + 1) q t - realV n q t) t :=
  (hasDerivAt_realR (n + 1) q ht).sub (hasDerivAt_realR n q ht)

@[simp] theorem realBeta_zero (n q : ℕ) : realBeta n q 0 = 0 := by simp [realBeta]

private theorem evalR_beta (n q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    evalR (theta (seriesHt (n + 1) q) * seriesHt n q -
      theta (seriesHt n q) * seriesHt (n + 1) q) t =
      realBeta n q t * (realH n q t * realH (n + 1) q t) := by
  have m0 := seriesHt_mem_entire n q
  have m1 := seriesHt_mem_entire (n + 1) q
  have t0 := theta_mem_entire m0
  have t1 := theta_mem_entire m1
  rw [evalR_sub (entire.mul_mem t1 m0) (entire.mul_mem t0 m1), evalR_mul t1 m0, evalR_mul t0 m1]
  have h0 := (realH_pos n q ht).ne'
  have h1 := (realH_pos (n + 1) q ht).ne'
  rw [realBeta, realR, realR]
  change _ * realH n q t - _ * realH (n + 1) q t = _
  field_simp

private theorem evalR_v (n q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    evalR (C ((n : ℝ) / (n + q)) * (seriesHt (n + 1) q * seriesHt (n - 1) q)) t =
      realV n q t * realH n q t ^ 2 := by
  have m1 := seriesHt_mem_entire (n + 1) q
  have m2 := seriesHt_mem_entire (n - 1) q
  rw [evalR_mul (C_mem_entire _) (entire.mul_mem m1 m2), evalR_mul m1 m2, evalR_C, realV]
  have h0 := (realH_pos n q ht).ne'
  change _ * (realH (n + 1) q t * realH (n - 1) q t) = _
  field_simp

/-- `v_{n+1} (n + 1 + q + β_{n+1} + β_n) = n + 1` for `q ≥ 1` and `t ≥ 0`. -/
theorem realV_mul {q : ℕ} (hq : 0 < q) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    realV (n + 1) q t * (n + 1 + q + realBeta (n + 1) q t + realBeta n q t) = n + 1 := by
  have h1 := evalR_beta n q ht
  have h2 := evalR_beta (n + 1) q ht
  have h3 := evalR_v (n + 1) q ht
  have m0 := seriesHt_mem_entire n q
  have m1 := seriesHt_mem_entire (n + 1) q
  have m2 := seriesHt_mem_entire (n + 1 + 1) q
  have p0 := realH_pos n q ht
  have p1 := realH_pos (n + 1) q ht
  have p2 := realH_pos (n + 1 + 1) q ht
  have mB0 := entire.sub_mem (entire.mul_mem (theta_mem_entire m1) m0)
    (entire.mul_mem (theta_mem_entire m0) m1)
  have mB1 := entire.sub_mem (entire.mul_mem (theta_mem_entire m2) m1)
    (entire.mul_mem (theta_mem_entire m1) m2)
  have mV := entire.mul_mem (C_mem_entire (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + q)))
    (entire.mul_mem m2 m0)
  have key : (C (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + q)) *
        (seriesHt (n + 1 + 1) q * seriesHt n q)) *
      (C ((n + 1 : ℝ) + q) * (seriesHt n q * (seriesHt (n + 1) q * seriesHt (n + 1 + 1) q)) +
        ((theta (seriesHt (n + 1 + 1) q) * seriesHt (n + 1) q -
          theta (seriesHt (n + 1) q) * seriesHt (n + 1 + 1) q) * seriesHt n q +
        (theta (seriesHt (n + 1) q) * seriesHt n q -
          theta (seriesHt n q) * seriesHt (n + 1) q) * seriesHt (n + 1 + 1) q)) =
      C (n + 1 : ℝ) * ((seriesHt (n + 1) q * seriesHt (n + 1) q) *
        (seriesHt n q * (seriesHt (n + 1) q * seriesHt (n + 1 + 1) q))) := by
    have a1 := vSeries_clear (n + 1) q
    rw [Nat.add_sub_cancel] at a1
    rw [← a1, ← betaSeries_clear, ← betaSeries_clear]
    linear_combination seriesHt (n + 1) q ^ 2 * (seriesHt n q *
      (seriesHt (n + 1) q * seriesHt (n + 1 + 1) q)) * vSeries_mul hq n
  have h4 := congrArg (evalR · t) key
  have m012 := entire.mul_mem m0 (entire.mul_mem m1 m2)
  have s1 := entire.mul_mem (C_mem_entire ((n + 1 : ℝ) + q)) m012
  have s2 := entire.mul_mem mB1 m0
  have s3 := entire.mul_mem mB0 m2
  rw [evalR_mul mV (entire.add_mem s1 (entire.add_mem s2 s3)), evalR_add s1 (entire.add_mem s2 s3),
    evalR_add s2 s3, evalR_mul (C_mem_entire _) m012, evalR_mul mB1 m0, evalR_mul mB0 m2,
    evalR_mul (C_mem_entire _) (entire.mul_mem (entire.mul_mem m1 m1) m012),
    evalR_mul (entire.mul_mem m1 m1) m012, evalR_mul m1 m1, evalR_mul m0 (entire.mul_mem m1 m2),
    evalR_mul m1 m2, evalR_C, evalR_C, h1, h2] at h4
  rw [Nat.add_sub_cancel] at h3
  rw [h3] at h4
  change _ * (_ * (realH n q t * (realH (n + 1) q t * realH (n + 1 + 1) q t)) +
    (_ * realH n q t + _ * realH (n + 1 + 1) q t)) = _ * (realH (n + 1) q t * realH (n + 1) q t *
      (realH n q t * (realH (n + 1) q t * realH (n + 1 + 1) q t))) at h4
  have hne : realH (n + 1) q t ^ 2 * (realH n q t * (realH (n + 1) q t *
    realH (n + 1 + 1) q t)) ≠ 0 := by positivity
  apply mul_right_cancel₀ hne
  linear_combination h4

/-- `t (1 - v_n) (1 - v_{n+1}) = β_n (β_n + q)` for `q ≥ 1` and `t ≥ 0`. -/
theorem one_sub_realV_mul {q : ℕ} (hq : 0 < q) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t * ((1 - realV n q t) * (1 - realV (n + 1) q t)) =
      realBeta n q t * (realBeta n q t + q) := by
  have h1 := evalR_beta n q ht
  have h2 := evalR_v n q ht
  have h3 := evalR_v (n + 1) q ht
  have m0 := seriesHt_mem_entire n q
  have m1 := seriesHt_mem_entire (n + 1) q
  have p0 := realH_pos n q ht
  have p1 := realH_pos (n + 1) q ht
  have mB := entire.sub_mem (entire.mul_mem (theta_mem_entire m1) m0)
    (entire.mul_mem (theta_mem_entire m0) m1)
  have mV (n : ℕ) := entire.mul_mem (C_mem_entire ((n : ℝ) / (n + q)))
    (entire.mul_mem (seriesHt_mem_entire (n + 1) q) (seriesHt_mem_entire (n - 1) q))
  have a1 := vSeries_clear n q
  have a2 := vSeries_clear (n + 1) q
  have a3 := betaSeries_clear n q
  have key : X * ((seriesHt n q * seriesHt n q -
        C ((n : ℝ) / (n + q)) * (seriesHt (n + 1) q * seriesHt (n - 1) q)) *
      (seriesHt (n + 1) q * seriesHt (n + 1) q - C (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + q)) *
        (seriesHt (n + 1 + 1) q * seriesHt (n + 1 - 1) q))) =
      (theta (seriesHt (n + 1) q) * seriesHt n q - theta (seriesHt n q) * seriesHt (n + 1) q) *
      ((theta (seriesHt (n + 1) q) * seriesHt n q - theta (seriesHt n q) * seriesHt (n + 1) q) +
        C (q : ℝ) * (seriesHt n q * seriesHt (n + 1) q)) := by
    rw [← a1, ← a2, ← a3]
    linear_combination (seriesHt n q * seriesHt (n + 1) q) ^ 2 * one_sub_vSeries_mul hq n
  have h4 := congrArg (evalR · t) key
  have s1 := entire.sub_mem (entire.mul_mem m0 m0) (mV n)
  have s2 := entire.sub_mem (entire.mul_mem m1 m1) (mV (n + 1))
  have s3 := entire.mul_mem (C_mem_entire (q : ℝ)) (entire.mul_mem m0 m1)
  rw [evalR_mul X_mem_entire (entire.mul_mem s1 s2), evalR_X, evalR_mul s1 s2,
    evalR_sub (entire.mul_mem m0 m0) (mV n), evalR_sub (entire.mul_mem m1 m1) (mV (n + 1)),
    evalR_mul mB (entire.add_mem mB s3), evalR_add mB s3, evalR_mul (C_mem_entire _)
    (entire.mul_mem m0 m1), evalR_mul m0 m0, evalR_mul m1 m1, evalR_mul m0 m1, evalR_C, h1, h2,
    h3] at h4
  change t * ((realH n q t * realH n q t - _) * (realH (n + 1) q t * realH (n + 1) q t - _)) =
    _ * (_ + _ * (realH n q t * realH (n + 1) q t)) at h4
  have hne : (realH n q t * realH (n + 1) q t) ^ 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hne
  linear_combination h4

/-! ### Signs -/

/-- `v_n ≥ 0` for `t ≥ 0`. -/
theorem realV_nonneg (n q : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ realV n q t := by
  have p0 := realH_pos n q ht
  have p1 := realH_pos (n + 1) q ht
  have p2 := realH_pos (n - 1) q ht
  rw [realV]
  positivity

theorem realV_at_zero (n q : ℕ) : realV n q 0 = (n : ℝ) / (n + q) := by
  have h (m : ℕ) : realH m q 0 = 1 := by
    rw [realH, evalR, tsum_eq_single 0 fun m hm ↦ by simp [hm]]
    simp [constantCoeff_seriesHt]
  simp [realV, h]

private theorem signs {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (∀ t ≥ 0, realV n q t < 1) ∧ ∀ t ≥ 0, 0 ≤ realBeta n q t := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  -- `β_n` increases through each of its zeros
  have hβ (n : ℕ) (hv : ∀ t ≥ 0, realV n q t < 1) (t : ℝ) (ht : 0 ≤ t)
      (h0 : realBeta n q t = 0) : 0 < realV (n + 1) q t - realV n q t := by
    rcases ht.eq_or_lt with rfl | ht'
    · rw [realV_at_zero, realV_at_zero, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    · have h1 := one_sub_realV_mul hq n ht
      rw [h0, zero_mul] at h1
      have h2 := hv t ht
      have h3 : 1 - realV (n + 1) q t = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h ht'.ne'
        · rcases mul_eq_zero.mp h with h | h
          · linarith
          · exact h
      linarith
  have hnn (n : ℕ) (hv : ∀ t ≥ 0, realV n q t < 1) (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ realBeta n q t := by
    have h := image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ ↦ (0 : ℝ)) (f' := fun _ ↦ 0)
      (B := realBeta n q) (B' := fun t ↦ realV (n + 1) q t - realV n q t) (a := 0) (b := t)
      continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _) (by simp)
      (fun s hs ↦ (hasDerivAt_realBeta n q hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hasDerivAt_realBeta n q hs.1).hasDerivWithinAt)
      (fun s hs h ↦ hβ n hv s hs.1 h.symm)
    exact h ⟨ht, le_rfl⟩
  have hv1 (n : ℕ) (hv : ∀ t ≥ 0, realV n q t < 1) (t : ℝ) (ht : 0 ≤ t) :
      realV (n + 1) q t < 1 := by
    rcases ht.eq_or_lt with rfl | ht'
    · rw [realV_at_zero, div_lt_one (by positivity)]
      linarith
    · have h1 := hnn n hv
      have h2 : realBeta n q t ≠ 0 := by
        intro h0
        have hmin : IsLocalMin (realBeta n q) t := by
          filter_upwards [Ioi_mem_nhds ht'] with s hs
          rw [h0]
          exact h1 s (le_of_lt hs)
        have := hmin.hasDerivAt_eq_zero (hasDerivAt_realBeta n q ht)
        exact (hβ n hv t ht h0).ne' this
      have h3 : 0 < realBeta n q t := lt_of_le_of_ne (h1 t ht) (Ne.symm h2)
      have h4 := one_sub_realV_mul hq n ht
      have h5 : 0 < t * ((1 - realV n q t) * (1 - realV (n + 1) q t)) := by
        rw [h4]; positivity
      have h6 := (mul_pos_iff_of_pos_left ht').mp h5
      have h7 : 0 < 1 - realV (n + 1) q t :=
        (pos_iff_pos_of_mul_pos h6).mp (sub_pos.mpr (hv t ht))
      linarith
  have hall : ∀ t ≥ 0, realV n q t < 1 := by
    induction n with
    | zero => intro t _; simp [realV]
    | succ n ih => exact fun t ht ↦ hv1 n ih t ht
  exact ⟨hall, hnn n hall⟩

/-- `v_n < 1` for `q ≥ 1` and `t ≥ 0`. -/
theorem realV_lt_one {q : ℕ} (hq : 0 < q) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : realV n q t < 1 :=
  (signs hq n).1 t ht

/-- `β_n ≥ 0` for `q ≥ 1` and `t ≥ 0`. -/
theorem realBeta_nonneg {q : ℕ} (hq : 0 < q) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ realBeta n q t :=
  (signs hq n).2 t ht

end LGT.OneLink

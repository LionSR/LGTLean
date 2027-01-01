/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.Defs
import LGTLean.Examples.OneLink.Scaling

/-!
# The large-`N` limit of the charge-`q` part of the `SU(N)` one-link integral

Borisenko, Chelnokov and Voloshyn conjecture (arXiv:2008.00773, equation `Hfunct_res`, and the
Summary) that
`H_N(h, q) = exp[N² (h² / 4 - P(x))]`, `x = q / N`, "gives an exact representation for the function
`H_N(h, |q|)` to all orders in `h` in the large `N` limit", with `P(x)` given by equation `Px_def`.

**The reading proved here.** `log H_N(h, q)` is a formal power series in `h`. For every `j`, the
coefficient of `h^j` in `N⁻² log H_N(h, q)` converges to the coefficient of `h^j` in
`h² / 4 - P(x)`, whenever `N → ∞` and `q / N → x` with `0 ≤ x < 1`
(`LGT.OneLink.tendsto_coeff_log_seriesH`). For `x ≥ 1` the series `Px_def` in `x` is not
available; the limit still exists for every `x ≥ 0` and is the rational function of `x` that the
series sums to for `x < 1` (`LGT.OneLink.exists_tendsto_coeff_log_seriesH`).

The displayed equation is not an identity at finite `N`: the corrections to the coefficients of
`N⁻² log H_N` are of relative order `N⁻²` (observed numerically, not proved here). The limit of the
function `N⁻² log H_N(h, q)` at a fixed real `h` is in
`LGTLean.Examples.OneLink.SmallCouplingLimit`.

**The proof.** The Toda equation `LGT.OneLink.seriesHt_toda` determines the coefficient of `t^{k+1}`
in `log H_N`, `t = (N h / 2)²`, from the second differences in `N` of the lower ones
(`LGT.OneLink.logCoeff_succ`, `LGT.OneLink.coeff_secondRatio`). By induction each is a rational
function of `(N, q)` of degree `-2k` whose leading part solves the limiting recursion
(`LGT.OneLink.scales_logCoeff`), and the coefficients of `h² / 4 - P(x)` solve the same recursion
(`LGT.OneLink.exists_limitSeries_rec`).
-/

open Finset PowerSeries Filter

open scoped Nat Topology

universe u

namespace LGT.OneLink

/-! ### The logarithm and the recursion for its coefficients -/

theorem mul_derivative_logOf {f : ℝ⟦X⟧} (hf : constantCoeff f = 1) :
    f * d⁄dX (logOf f) = d⁄dX f := by
  have h0 : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have h1 := congrArg (PowerSeries.subst (f - 1)) (derivative_log_mul_one_add_X (A := ℝ))
  have h2 : PowerSeries.subst (f - 1) (1 : ℝ⟦X⟧) = (1 : ℝ⟦X⟧) := by
    rw [← coe_substAlgHom h0, map_one]
  rw [subst_mul h0, subst_add h0, subst_X h0, h2, add_sub_cancel] at h1
  rw [logOf_eq, derivative_subst h0, map_sub, Derivation.map_one_eq_zero, sub_zero]
  linear_combination d⁄dX f * h1

/-- `H_{N+1} H_{N-1} / H_N²`, as a formal power series in `t`. -/
noncomputable def secondRatio (N q : ℕ) : ℝ⟦X⟧ :=
  seriesHt (N + 1) q * seriesHt (N - 1) q * ((seriesHt N q)⁻¹) ^ 2

/-- The coefficient of `t^k` in `log H_N`, `t = (N h / 2)²`. -/
noncomputable def logCoeff (k N q : ℕ) : ℝ := coeff k (logOf (seriesHt N q))

theorem theta_logOf {f : ℝ⟦X⟧} (hf : constantCoeff f = 1) : f * theta (logOf f) = theta f := by
  rw [theta_apply, theta_apply]
  linear_combination X * mul_derivative_logOf hf

theorem logCoeff_succ (k n q : ℕ) :
    ((k + 1 : ℝ) ^ 2) * logCoeff (k + 1) (n + 1) q =
      ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + q) * coeff k (secondRatio (n + 1) q) := by
  have h1 := theta_logOf (constantCoeff_seriesHt (n + 1) q)
  have h2 : seriesHt (n + 1) q * (seriesHt (n + 1) q)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [constantCoeff_seriesHt])
  have h3 := seriesHt_toda n q
  have h4 : theta (theta (logOf (seriesHt (n + 1) q))) =
      C ((n + 1) / (n + 1 + q) : ℝ) * (X * secondRatio (n + 1) q) := by
    have h5 := congrArg theta h1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h5
    have h6 : seriesHt (n + 1) q ≠ 0 := left_ne_zero_of_mul_eq_one h2
    apply mul_left_cancel₀ (pow_ne_zero 2 h6)
    rw [secondRatio, Nat.add_sub_cancel]
    linear_combination seriesHt (n + 1) q * h5 + h3 -
      (theta (seriesHt (n + 1) q)) * h1 -
      C ((n + 1) / (n + 1 + q) : ℝ) * (X * (seriesHt (n + 2) q * seriesHt n q)) *
        (seriesHt (n + 1) q * (seriesHt (n + 1) q)⁻¹ + 1) * h2
  have h5 := congrArg (coeff (k + 1)) h4
  rw [coeff_theta, coeff_theta, coeff_C_mul, coeff_succ_X_mul] at h5
  rw [logCoeff]
  push_cast at h5 ⊢
  linear_combination h5

theorem coeff_zero_secondRatio (N q : ℕ) : coeff 0 (secondRatio N q) = 1 := by
  simp [secondRatio, constantCoeff_seriesHt]

theorem coeff_secondRatio (k N q : ℕ) :
    (k : ℝ) * coeff k (secondRatio N q) = ∑ p ∈ antidiagonal k, p.1 *
      (logCoeff p.1 (N + 1) q + logCoeff p.1 (N - 1) q - 2 * logCoeff p.1 N q) *
        coeff p.2 (secondRatio N q) := by
  have h1 (M : ℕ) := theta_logOf (constantCoeff_seriesHt M q)
  have h2 : seriesHt N q * (seriesHt N q)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [constantCoeff_seriesHt])
  have h3 : theta (secondRatio N q) = (theta (logOf (seriesHt (N + 1) q)) +
      theta (logOf (seriesHt (N - 1) q)) - C 2 * theta (logOf (seriesHt N q))) *
        secondRatio N q := by
    have h4 : theta (seriesHt N q)⁻¹ = -((seriesHt N q)⁻¹ ^ 2 * theta (seriesHt N q)) := by
      rw [theta_apply, derivative_inv', theta_apply]; ring
    rw [secondRatio]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, h4, ← h1,
      map_ofNat]
    push_cast
    linear_combination (-2 * seriesHt (N + 1) q * seriesHt (N - 1) q * (seriesHt N q)⁻¹ ^ 2 *
      theta (logOf (seriesHt N q))) * h2
  have h5 := congrArg (coeff k) h3
  rw [coeff_theta, coeff_mul] at h5
  rw [h5]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [map_sub, map_add, coeff_C_mul, coeff_theta, coeff_theta, coeff_theta, logCoeff, logCoeff,
    logCoeff]
  ring

/-! ### The scaling form of the coefficients -/

/-- The coefficient of `t^{k+1}` in `log H_N` is, up to lower order, homogeneous of degree
`-2k` in `(N, q)`, with symbol the coefficient of `h² / 4 - P(x)`. -/
theorem scales_logCoeff (k : ℕ) :
    Scales (-(2 * k)) (logCoeff (k + 1)) (limitSeries (k + 1)) := by
  obtain ⟨ε, h0, h1, h2⟩ := exists_limitSeries_rec
  suffices h : Scales (-(2 * k)) (fun N q ↦ coeff k (secondRatio N q)) (ε k) ∧
      Scales (-(2 * k)) (logCoeff (k + 1)) (limitSeries (k + 1)) from h.2
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hε : Scales (-(2 * k)) (fun N q ↦ coeff k (secondRatio N q)) (ε k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa [coeff_zero_secondRatio, constantCoeff_seriesHt, h0] using Scales.const 1
      · have hk' : (k : ℝ) ≠ 0 := by positivity
        have h3 : Scales (-(2 * k)) (fun N q ↦ ∑ p ∈ antidiagonal k, p.1 *
            (logCoeff p.1 (N + 1) q + logCoeff p.1 (N - 1) q - 2 * logCoeff p.1 N q) *
              coeff p.2 (secondRatio N q)) (∑ p ∈ antidiagonal k, (p.1 : ℝ⟦X⟧) *
            eulerD (1 - 2 * p.1) (eulerD (2 - 2 * p.1) (limitSeries p.1)) * ε p.2) := by
          refine Scales.sum _ fun p hp ↦ ?_
          obtain ⟨a, b⟩ := p
          have hab : a + b = k := mem_antidiagonal.mp hp
          cases a with
          | zero => exact ⟨_, _, by simpa using HasSymbol.zero _, 0, by simp⟩
          | succ a =>
            have h4 := (((ih a (by omega)).2.secondDiff).const_mul ((a + 1 : ℕ) : ℝ)).mul
              (ih b (by omega)).1
            have e1 : (-(2 * (a : ℤ)) - 2 + -(2 * (b : ℤ))) = -(2 * (k : ℤ)) := by
              rw [← hab]; push_cast; ring
            have e2 : (((-(2 * (a : ℤ)) - 1 : ℤ)) : ℝ) = 1 - 2 * ((a + 1 : ℕ) : ℝ) := by
              push_cast; ring
            have e3 : ((-(2 * (a : ℤ)) : ℤ) : ℝ) = 2 - 2 * ((a + 1 : ℕ) : ℝ) := by
              push_cast; ring
            rw [e1, ← Int.cast_one, ← Int.cast_sub, e2, e3, map_natCast] at h4
            exact h4
        have h5 := h3.const_mul ((k : ℝ)⁻¹)
        rw [← h2 k] at h5
        have e4 : C (k : ℝ)⁻¹ * ((k : ℝ⟦X⟧) * ε k) = ε k := by
          have : (k : ℝ⟦X⟧) = C (k : ℝ) := by simp
          rw [this, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk', map_one, one_mul]
        rw [e4] at h5
        refine h5.congr (K := 0) fun N _ q ↦ ?_
        rw [← coeff_secondRatio, inv_mul_cancel_left₀ hk']
    refine ⟨hε, ?_⟩
    have hk : ((k + 1 : ℝ) ^ 2) ≠ 0 := by positivity
    have h6 := (Scales.ratio.mul hε).const_mul (((k + 1 : ℝ) ^ 2)⁻¹)
    have e5 : C (((k + 1 : ℝ) ^ 2)⁻¹) * ((1 + X)⁻¹ * ε k) = limitSeries (k + 1) := by
      have e6 : (1 + X : ℝ⟦X⟧) * (1 + X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
      have e7 : C (((k + 1 : ℝ) ^ 2)⁻¹) * C ((k + 1 : ℝ) ^ 2) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hk, map_one]
      rw [← h1 k]
      linear_combination (C (((k + 1 : ℝ) ^ 2)⁻¹) * C ((k + 1 : ℝ) ^ 2) *
        limitSeries (k + 1)) * e6 + limitSeries (k + 1) * e7
    rw [e5, zero_add] at h6
    refine h6.congr (K := 1) fun N hN q ↦ ?_
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [← logCoeff_succ, inv_mul_cancel_left₀ hk]

/-! ### The theorem in the variable `h` -/

/-- `P(x)`, equation `Px_def` of arXiv:2008.00773, as a formal power series in `h`: the
coefficient of `h^{2k+2}` is `2^{-(2k+2)} / (k + 1) · Σ_{m ≥ 1} x^m (-1)^{m+1} Ω(k, m)`. -/
noncomputable def seriesP (x : ℝ) : ℝ⟦X⟧ :=
  mk fun j ↦ if 2 ∣ j ∧ j ≠ 0 then
    (1 / 2) ^ j * ∑' m : ℕ, x ^ (m + 1) * (-1) ^ (m + 1 + 1) *
      (omega (j / 2 - 1) (m + 1) / ((j / 2 - 1 : ℕ) + 1)) else 0

theorem seriesH_eq (N q : ℕ) :
    seriesH N q = expand 2 two_ne_zero (rescale ((N / 2 : ℝ) ^ 2) (seriesHt N q)) := by
  ext j
  rw [coeff_expand, seriesH, coeff_mk]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ two_pos, coeff_rescale, seriesHt, coeff_mk, ← pow_mul]
    ring
  · rfl

theorem logOf_expand_rescale {f : ℝ⟦X⟧} (hf : constantCoeff f = 1) (a : ℝ) :
    logOf (expand 2 two_ne_zero (rescale a f)) = expand 2 two_ne_zero (rescale a (logOf f)) := by
  have h0 : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have h1 : HasSubst (a • X : ℝ⟦X⟧) := HasSubst.smul_X' a
  have h2 : HasSubst (X ^ 2 : ℝ⟦X⟧) := HasSubst.X_pow two_ne_zero
  have h3 (g : ℝ⟦X⟧) : expand 2 two_ne_zero (rescale a g) =
      g.subst (PowerSeries.subst (X ^ 2 : ℝ⟦X⟧) (a • X : ℝ⟦X⟧)) := by
    rw [rescale_eq_subst, expand_apply, subst_comp_subst_apply h1 h2]
  have h4 : HasSubst (PowerSeries.subst (X ^ 2 : ℝ⟦X⟧) (a • X : ℝ⟦X⟧)) := by
    have := h1.comp h2
    rwa [coe_substAlgHom] at this
  have h5 : (f - 1).subst (PowerSeries.subst (X ^ 2 : ℝ⟦X⟧) (a • X : ℝ⟦X⟧)) =
      expand 2 two_ne_zero (rescale a f) - 1 := by
    rw [← h3, map_sub, map_sub, map_one, map_one]
  rw [h3 (logOf f), logOf_eq, logOf_eq, subst_comp_subst_apply h0 h4, h5]

/-- The coefficients of `log H_N(h, q)` in `h`. -/
theorem coeff_logOf_seriesH (N q j : ℕ) :
    coeff j (logOf (seriesH N q)) =
      if 2 ∣ j then (N / 2 : ℝ) ^ j * logCoeff (j / 2) N q else 0 := by
  rw [seriesH_eq, logOf_expand_rescale (constantCoeff_seriesHt N q), coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ two_pos, coeff_rescale, ← pow_mul, logCoeff]
  · rfl

/-- `exp (log H_N) = H_N`: the formal logarithm is the logarithm. -/
theorem exp_logOf_seriesH (N q : ℕ) : (exp ℝ).subst (logOf (seriesH N q)) = seriesH N q := by
  have hf : constantCoeff (seriesH N q) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, seriesH, coeff_mk]
    simp [coeffB_zero]
  have h0 : HasSubst (seriesH N q - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have h2 : PowerSeries.subst (seriesH N q - 1) (1 : ℝ⟦X⟧) = (1 : ℝ⟦X⟧) := by
    rw [← coe_substAlgHom h0, map_one]
  rw [logOf_eq, ← subst_comp_subst_apply HasSubst.log h0, subst_exp_log, subst_add h0,
    subst_X h0, h2, add_sub_cancel]

/-- The coefficients of `h² / 4 - P(x)` are the sums of the formal series `limitSeries`. -/
theorem coeff_exponent {x y : ℝ} {k : ℕ}
    (h : HasSum (fun m ↦ coeff m (limitSeries (k + 1)) * x ^ m) y) :
    coeff (2 * (k + 1)) (C (1 / 4 : ℝ) * X ^ 2 - seriesP x) = (1 / 2) ^ (2 * (k + 1)) * y := by
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have h2 : ∑' m : ℕ, x ^ (m + 1) * (-1) ^ (m + 1 + 1) * (omega k (m + 1) / ((k : ℝ) + 1)) =
      -(y - ∑ i ∈ range 1, coeff i (limitSeries (k + 1)) * x ^ i) := by
    rw [← h1.neg.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [limitSeries, coeff_mk, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    push_cast
    ring
  have h3 : (2 : ℕ) ∣ 2 * (k + 1) ∧ 2 * (k + 1) ≠ 0 := ⟨dvd_mul_right _ _, by omega⟩
  have h4 : 2 * (k + 1) / 2 - 1 = k := by omega
  rw [map_sub, coeff_C_mul, coeff_X_pow, seriesP, coeff_mk, ite_eq_left h3, h4, h2]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [limitSeries]
    ring
  · have h5 : 2 * (k + 1) ≠ 2 := by omega
    simp [limitSeries, hk.ne']

/-- The series in `x` that defines `P(x)` at each order in `h` converges for `|x| < 1`, so that
`LGT.OneLink.seriesP` is a genuine sum there. -/
theorem summable_seriesP {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    Summable fun m : ℕ ↦ x ^ (m + 1) * (-1) ^ (m + 1 + 1) * (omega k (m + 1) / ((k : ℝ) + 1)) := by
  obtain ⟨P, r, hP, -⟩ := Scales.exists_tendsto.{0} (scales_logCoeff k)
  refine ((summable_nat_add_iff 1).mpr (hP x hx).summable).neg.congr fun m ↦ ?_
  simp only [limitSeries, coeff_mk, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  push_cast
  ring

/-- The limit exists for every `x ≥ 0`, and is a rational function of `x` with a power of `1 + x`
as denominator; for `|x| < 1` it is the coefficient of `h² / 4 - P(x)`. The series `Px_def` in
`x` diverges for `x > 1`, and there this rational function is what `P(x)` stands for. -/
theorem exists_tendsto_coeff_log_seriesH (k : ℕ) : ∃ (R : Polynomial ℝ) (r : ℕ),
    (∀ x : ℝ, |x| < 1 → coeff (2 * (k + 1)) (C (1 / 4 : ℝ) * X ^ 2 - seriesP x) =
      R.eval x / (1 + x) ^ r) ∧
    ∀ {ι : Type u} {l : Filter ι} {N q : ι → ℕ} {x : ℝ}, 0 ≤ x → Tendsto N l atTop →
      Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x) →
      Tendsto (fun i ↦ coeff (2 * (k + 1)) (logOf (seriesH (N i) (q i))) / (N i : ℝ) ^ 2) l
        (𝓝 (R.eval x / (1 + x) ^ r)) := by
  obtain ⟨P, r, hP, hlim⟩ := (scales_logCoeff k).exists_tendsto
  refine ⟨Polynomial.C ((1 / 2) ^ (2 * (k + 1))) * P, r, fun x hx ↦ ?_,
    fun {ι l N q x} hx0 hN hq ↦ ?_⟩
  · rw [coeff_exponent (hP x hx), Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]
    refine ((hlim hx0 hN hq).const_mul _).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with i hi
    have hi' : (N i : ℝ) ≠ 0 := by positivity
    rw [coeff_logOf_seriesH, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ two_pos,
      zpow_neg, div_inv_eq_mul]
    have e1 : (N i : ℝ) ^ (2 * (k : ℤ)) = (N i : ℝ) ^ (2 * k) := by
      rw [← zpow_natCast]; push_cast; rfl
    rw [e1, one_div, inv_pow, div_pow]
    field_simp
    ring

/-- **Equation `Hfunct_res` of arXiv:2008.00773, order by order in `h`.** Let `N → ∞` and
`q / N → x` with `0 ≤ x < 1`. For every `j`, the coefficient of `h^j` in `N⁻² log H_N(h, q)`
converges to the coefficient of `h^j` in `h² / 4 - P(x)`. -/
theorem tendsto_coeff_log_seriesH {ι : Type u} {l : Filter ι} {N q : ι → ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hN : Tendsto N l atTop)
    (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) (j : ℕ) :
    Tendsto (fun i ↦ coeff j (logOf (seriesH (N i) (q i))) / (N i : ℝ) ^ 2) l
      (𝓝 (coeff j (C (1 / 4 : ℝ) * X ^ 2 - seriesP x))) := by
  by_cases h2 : 2 ∣ j ∧ j ≠ 0
  · obtain ⟨⟨k', rfl⟩, hk⟩ := h2
    obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
    obtain ⟨R, r, hR, hlim⟩ := exists_tendsto_coeff_log_seriesH k
    rw [hR x (by rwa [abs_of_nonneg hx0])]
    exact hlim hx0 hN hq
  · have e1 (i : ι) : coeff j (logOf (seriesH (N i) (q i))) = 0 := by
      rw [coeff_logOf_seriesH]
      split_ifs with h
      · obtain rfl : j = 0 := by_contra fun h0 ↦ h2 ⟨h, h0⟩
        rw [Nat.zero_div, logCoeff, coeff_zero_eq_constantCoeff_apply,
          constantCoeff_logOf (constantCoeff_seriesHt _ _), mul_zero]
      · rfl
    have e2 : j ≠ 2 := fun h ↦ h2 ⟨by simp [h], by simp [h]⟩
    simp_rw [e1, zero_div]
    rw [map_sub, coeff_C_mul, coeff_X_pow, seriesP, coeff_mk, ite_eq_right h2, ite_eq_right e2]
    simpa using tendsto_const_nhds

end LGT.OneLink

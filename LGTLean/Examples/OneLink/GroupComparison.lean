/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SmallCouplingLimit
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# `SU(N)` against `U(N)` at a small coupling

For `A = e^μ` and `B = e^{-μ}` the one-link integral of arXiv:2008.00773 is, over `SU(N)`, the sum
`Σ_{q ∈ ℤ} (N h / 2)^{|q| N} e^{N μ q} A_N(|q|) H_N(h, |q|)` (equation `SUN_integral_1`), and over
`U(N)` its term `q = 0`. Both are taken here as definitions (`LGT.OneLink.sunSeries`,
`LGT.OneLink.unValue`); they are identified with the Haar integrals in
`LGTLean.Examples.OneLink.HaarIntegral`.

If `0 ≤ h` and `h e^{1 + |μ|} < 2`, the quotient of the two tends to `1`
(`LGT.OneLink.tendsto_sunSeries_div`), so that the two groups have the same limit of
`N⁻² log Z` (`LGT.OneLink.tendsto_log_sunSeries_sub`), also for `μ ≠ 0`. This is a part of the
`U(N)` regime at small `h` of Section 3 of the source, which extends to its critical line
`critical_line`; it is not in conflict with the statement of the source that for `Re A ≠ Re B` the
limits are not equal "for all values of `h`". For that statement see
`LGTLean.Examples.OneLink.EqualCharge`.

The bounds are `H_N(h, q) ≤ H_N(h, 0)` (`LGT.OneLink.realH_le`) and
`A_N(q) ≤ (e / N)^{N q}` (`LGT.OneLink.coeffA_le`).
-/

open Finset PowerSeries Filter

open scoped Nat Topology

namespace LGT.OneLink

/-! ### Monotonicity in the charge -/

theorem coeffB_eq_sum (N r q : ℕ) :
    open Classical in
    coeffB N r q = ∑ lam ∈ (piAntidiag (univ : Finset (Fin N)) r).filter Antitone,
      dimSym lam * (detA N (fun i ↦ lam i.rev + q) / coeffA N q) := by
  classical
  have h1 := coeffQ_eq N r q
  have h2 := coeffA_ne_zero N q
  have h3 : ((r + q * N)! : ℝ) ≠ 0 := by positivity
  rw [coeffQ] at h1
  apply mul_left_cancel₀ (mul_ne_zero h3 h2)
  rw [← h1, mul_sum]
  refine sum_congr rfl fun lam h ↦ ?_
  simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at h
  rw [dimSym_eq (fun i ↦ lam i + q), sum_add_distrib, h.1]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [mul_comm N q]
  field_simp

private theorem detA_div (N q : ℕ) (k : Fin N → ℕ) :
    detA N (fun i ↦ k i + q) / coeffA N q = (∏ i : Fin N, (((q + i)! : ℝ) / (k i + q + i)!)) *
      (detA N k / coeffA N 0 * ∏ i : Fin N, ((k i + i)! : ℝ) / (i : ℕ)!) := by
  have hv (c : ℕ) (f : Fin N → ℕ) :
      (Matrix.vandermonde fun i : Fin N ↦ ((f i + c + i : ℕ) : ℝ)).det =
        (Matrix.vandermonde fun i : Fin N ↦ ((f i + i : ℕ) : ℝ)).det := by
    have : (fun i : Fin N ↦ ((f i + c + i : ℕ) : ℝ)) =
        fun i ↦ ((f i + i : ℕ) : ℝ) + c := by ext i; push_cast; ring
    rw [this, Matrix.det_vandermonde_add]
  have h0 := hv q fun _ ↦ 0
  simp only [zero_add] at h0
  have hne : (Matrix.vandermonde fun i : Fin N ↦ ((i : ℕ) : ℝ)).det ≠ 0 := by
    have := coeffA_ne_zero N 0
    rw [coeffA, detA_eq] at this
    simpa using right_ne_zero_of_mul this
  have p1 : ∏ i : Fin N, ((k i + q + i)! : ℝ) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have p2 : ∏ i : Fin N, ((q + i)! : ℝ) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have p3 : ∏ i : Fin N, ((k i + i)! : ℝ) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have p4 : ∏ i : Fin N, (((i : ℕ)! : ℕ) : ℝ) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  rw [coeffA, coeffA, detA_eq, detA_eq, detA_eq, detA_eq, hv q k, h0]
  simp only [zero_add, prod_inv_distrib, prod_div_distrib]
  field_simp

theorem coeffB_le (N r q : ℕ) : coeffB N r q ≤ coeffB N r 0 := by
  classical
  rw [coeffB_eq_sum, coeffB_eq_sum]
  refine sum_le_sum fun lam h ↦ ?_
  have hanti := (mem_filter.mp h).2
  refine mul_le_mul_of_nonneg_left ?_ (dimSym_nonneg hanti)
  have hD : 0 ≤ detA N fun i ↦ lam i.rev := by
    have h1 := dimSym_nonneg hanti
    rw [dimSym_eq] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  rw [detA_div N q fun i ↦ lam i.rev, detA_div N 0 fun i ↦ lam i.rev]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (div_nonneg hD (coeffA_pos N 0).le)
    (prod_nonneg fun _ _ ↦ by positivity))
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  -- `(q + i)! / (k + q + i)!` decreases with `q`
  have key (k m : ℕ) : (m ! : ℝ) / (k + m)! ≤ ((i : ℕ)! : ℝ) / (k + i)! ∨ m < i := by
    by_cases hm : m < i
    · exact Or.inr hm
    · left
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : m ! * (m + 1).ascFactorial k = (k + m)! := by
        rw [Nat.factorial_mul_ascFactorial, add_comm]
      have h2 : (i : ℕ)! * ((i : ℕ) + 1).ascFactorial k = (k + i)! := by
        rw [Nat.factorial_mul_ascFactorial, add_comm]
      have h3 : ((i : ℕ) + 1).ascFactorial k ≤ (m + 1).ascFactorial k := by
        clear h1 h2
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
          exact Nat.mul_le_mul (by omega) ih
      rw [← h1, ← h2]
      have : m ! * ((i : ℕ)! * ((i : ℕ) + 1).ascFactorial k) ≤
          (i : ℕ)! * (m ! * (m + 1).ascFactorial k) := by
        calc _ = (i : ℕ)! * m ! * ((i : ℕ) + 1).ascFactorial k := by ring
          _ ≤ (i : ℕ)! * m ! * (m + 1).ascFactorial k := Nat.mul_le_mul_left _ h3
          _ = _ := by ring
      exact_mod_cast this
  have h1 := (key (lam i.rev) (q + i)).resolve_right (by omega)
  simpa [add_assoc] using h1

theorem realH_le (N q : ℕ) {t : ℝ} (ht : 0 ≤ t) : realH N q t ≤ realH N 0 t := by
  refine (seriesHt_mem_entire N q t).of_norm.tsum_le_tsum (fun n ↦ ?_)
    (seriesHt_mem_entire N 0 t).of_norm
  rw [seriesHt, seriesHt, coeff_mk, coeff_mk]
  have := coeffB_le N n q
  gcongr

/-- `A_N(q) ≤ (e / N)^{N q}`, in the form `N^{N q} A_N(q) ≤ e^{N q}`. -/
theorem coeffA_le (N q : ℕ) : ((N : ℝ) ^ N) ^ q * coeffA N q ≤ (Real.exp N) ^ q := by
  have h1 : coeffA N q ≤ ((N ! : ℝ) ^ q)⁻¹ := by
    rw [coeffA_eq, ← prod_range_add_one_eq_factorial, Nat.cast_prod, ← prod_pow, ← prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), add_comm q i]
    exact_mod_cast Nat.factorial_mul_pow_le_factorial
  have h2 : (N : ℝ) ^ N / N ! ≤ Real.exp N := Real.pow_div_factorial_le_exp _ (by positivity) N
  calc ((N : ℝ) ^ N) ^ q * coeffA N q ≤ ((N : ℝ) ^ N) ^ q * ((N ! : ℝ) ^ q)⁻¹ := by gcongr
    _ = ((N : ℝ) ^ N / N !) ^ q := by rw [div_pow, div_eq_mul_inv]
    _ ≤ _ := by gcongr

/-! ### The comparison -/

/-- The term of charge `q` of equation `SUN_integral_1` of arXiv:2008.00773. -/
noncomputable def sunTerm (N : ℕ) (h μ : ℝ) (q : ℤ) : ℝ :=
  (N * h / 2) ^ (q.natAbs * N) * Real.exp (N * μ * q) * coeffA N q.natAbs *
    evalR (seriesH N q.natAbs) h

/-- The `SU(N)` one-link integral at `A = e^μ`, `B = e^{-μ}`, equation `SUN_integral_1` of
arXiv:2008.00773. -/
noncomputable def sunSeries (N : ℕ) (h μ : ℝ) : ℝ := ∑' q : ℤ, sunTerm N h μ q

/-- The `U(N)` one-link integral: the term `q = 0`. -/
noncomputable def unValue (N : ℕ) (h : ℝ) : ℝ := evalR (seriesH N 0) h

theorem unValue_pos (N : ℕ) (h : ℝ) : 0 < unValue N h := by
  rw [unValue, evalR_seriesH]; exact realH_pos N 0 (by positivity)

theorem sunTerm_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (μ : ℝ) (q : ℤ) : 0 ≤ sunTerm N h μ q := by
  have h1 := (coeffA_pos N q.natAbs).le
  have h2 : 0 ≤ evalR (seriesH N q.natAbs) h := by
    rw [evalR_seriesH]; exact (realH_pos _ _ (by positivity)).le
  rw [sunTerm]
  positivity

theorem sunTerm_zero (N : ℕ) (h μ : ℝ) : sunTerm N h μ 0 = unValue N h := by
  have : coeffA N 0 = 1 := by
    rw [coeffA_eq]
    exact prod_eq_one fun i _ ↦ by rw [zero_add]; exact div_self (by positivity)
  simp [sunTerm, unValue, this]

/-- The term of charge `q` is at most `(h e^{1 + |μ|} / 2)^{N |q|}` times the `U(N)` integral. -/
theorem sunTerm_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (μ : ℝ) (q : ℤ) :
    sunTerm N h μ q ≤ ((h * Real.exp (1 + |μ|) / 2) ^ N) ^ q.natAbs * unValue N h := by
  have h1 : evalR (seriesH N q.natAbs) h ≤ unValue N h := by
    rw [unValue, evalR_seriesH, evalR_seriesH]
    exact realH_le N _ (by positivity)
  have h2 := coeffA_le N q.natAbs
  have h3 : Real.exp (N * μ * q) ≤ (Real.exp |μ| ^ N) ^ q.natAbs := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have h4 : (q.natAbs : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h4]
    calc (N : ℝ) * μ * q = N * (μ * q) := by ring
      _ ≤ N * |μ * q| := by gcongr; exact le_abs_self _
      _ = _ := by rw [abs_mul]; ring
  have hu := (unValue_pos N h).le
  have hv : 0 ≤ evalR (seriesH N q.natAbs) h := by
    rw [evalR_seriesH]; exact (realH_pos _ _ (by positivity)).le
  have hA := (coeffA_pos N q.natAbs).le
  have h5 : (N * h / 2) ^ (q.natAbs * N) * coeffA N q.natAbs ≤
      ((h / 2) ^ N) ^ q.natAbs * (Real.exp N) ^ q.natAbs := by
    have e : (N * h / 2 : ℝ) ^ (q.natAbs * N) =
        ((h / 2) ^ N) ^ q.natAbs * ((N : ℝ) ^ N) ^ q.natAbs := by
      rw [mul_comm q.natAbs N, pow_mul, ← mul_pow, ← mul_pow]; congr 2; ring
    rw [e, mul_assoc]
    gcongr
  calc sunTerm N h μ q
      = ((N * h / 2) ^ (q.natAbs * N) * coeffA N q.natAbs) * Real.exp (N * μ * q) *
        evalR (seriesH N q.natAbs) h := by rw [sunTerm]; ring
    _ ≤ (((h / 2) ^ N) ^ q.natAbs * (Real.exp N) ^ q.natAbs) * (Real.exp |μ| ^ N) ^ q.natAbs *
        unValue N h := by gcongr
    _ = _ := by
        have e1 : Real.exp N = Real.exp 1 ^ N := by rw [← Real.exp_natCast_mul, mul_one]
        have e2 : h * Real.exp (1 + |μ|) / 2 = h / 2 * Real.exp 1 * Real.exp |μ| := by
          rw [Real.exp_add]; ring
        rw [e1, e2, mul_pow, mul_pow, mul_pow, mul_pow]

private theorem hasSum_natAbs {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun q : ℤ ↦ ρ ^ q.natAbs) (1 + 2 * (ρ * (1 - ρ)⁻¹)) := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left ρ
  have h2 : HasSum (fun n : ℕ ↦ ρ ^ (n + 1)) (ρ * (1 - ρ)⁻¹) :=
    h.congr_fun fun n ↦ by rw [pow_succ, mul_comm]
  have h3 := HasSum.of_add_one_of_neg_add_one (f := fun q : ℤ ↦ ρ ^ q.natAbs)
    (h2.congr_fun fun n ↦ by congr 1) (h2.congr_fun fun n ↦ by congr 1)
  convert h3 using 1
  simp
  ring

variable {h μ : ℝ}

/-- **The `SU(N)` and `U(N)` integrals agree in the limit** for `0 < h`, `h e^{1 + |μ|} < 2`. -/
theorem tendsto_sunSeries_div (hh : 0 ≤ h) (hμ : h * Real.exp (1 + |μ|) < 2) :
    Tendsto (fun N ↦ sunSeries N h μ / unValue N h) atTop (𝓝 1) := by
  let ρ : ℝ := h * Real.exp (1 + |μ|) / 2
  have h0 : 0 ≤ ρ := by positivity
  have h1 : ρ < 1 := by simp only [ρ]; linarith
  have hlim : Tendsto (fun N : ℕ ↦ 1 + 2 * (ρ ^ N * (1 - ρ ^ N)⁻¹)) atTop (𝓝 1) := by
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
    have h3 := ((h2.mul ((h2.const_sub 1).inv₀ (by norm_num))).const_mul 2).const_add 1
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN1 : ρ ^ N < 1 := pow_lt_one₀ h0 h1 hN.ne'
    have hs := (hasSum_natAbs (pow_nonneg h0 N) hN1).mul_right (unValue N h)
    have hsum : Summable (sunTerm N h μ) :=
      Summable.of_nonneg_of_le (sunTerm_nonneg N hh μ) (sunTerm_le N hh μ) hs.summable
    have hu := unValue_pos N h
  · rw [le_div_iff₀ hu, one_mul, ← sunTerm_zero N h μ]
    exact hsum.le_tsum 0 fun q _ ↦ sunTerm_nonneg N hh μ q
  · rw [div_le_iff₀ hu, ← hs.tsum_eq]
    exact hsum.tsum_le_tsum (sunTerm_le N hh μ) hs.summable

/-- The two groups have the same limit of `N⁻² log Z`: the difference tends to zero. Here
`A = e^μ`, `B = e^{-μ}`, and `μ` may be nonzero. -/
theorem tendsto_log_sunSeries_sub (hh : 0 ≤ h) (hμ : h * Real.exp (1 + |μ|) < 2) :
    Tendsto (fun N : ℕ ↦ Real.log (sunSeries N h μ) / (N : ℝ) ^ 2 -
      Real.log (unValue N h) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 := tendsto_sunSeries_div hh hμ
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h2
  have h3 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have h4 := h2.mul h3
  rw [zero_mul] at h4
  refine h4.congr' ?_
  filter_upwards [h1.eventually_const_lt one_half_lt_one] with N hN
  have hu := unValue_pos N h
  have hs : 0 < sunSeries N h μ := by
    by_contra hneg
    have := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hu.le
    linarith
  rw [Function.comp_apply, Real.log_div hs.ne' hu.ne']
  ring

end LGT.OneLink

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.CriticalLine
import LGTLean.Examples.OneLink.HaarMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import QICLean.Probability.Haar.UnitaryHaar

/-!
# The one-link integrals over `SU(N)` and `U(N)` as Haar integrals

For a left invariant probability measure on `SU(N)`, that is the Haar measure, and `N ≥ 1`,
`∫ exp[(N h / 2) (e^μ Tr U + e^{-μ} Tr U†)] dU`
`= Σ_{q ∈ ℤ} (N h / 2)^{|q| N} e^{N μ q} A_N(|q|) H_N(h, |q|)`
(`LGT.OneLink.integral_exp_eq_sunSeries`): equation `Z_quark` of arXiv:2008.00773 for `C = 1`
equals equation `SUN_integral_1`, which was taken as the definition of the integral in
`LGTLean.Examples.OneLink.GroupComparison`. Over `U(N)` the integral is the term `q = 0`, for every
`μ` (`LGT.OneLink.integral_exp_eq_unValue`).

With `LGTLean.Examples.OneLink.FreeEnergy` and `LGTLean.Examples.OneLink.CriticalLine` this gives
the large-`N` limits of the Haar integrals themselves: `LGT.OneLink.tendsto_log_integral_SU`,
`LGT.OneLink.tendsto_log_integral_U`, the latter being the Gross–Witten–Wadia solution
(`LGT.OneLink.tendsto_log_integral_U_of_lt`, `LGT.OneLink.tendsto_log_integral_U_of_ge`).
-/

open Finset Matrix MeasureTheory Filter TensorPower

open scoped Nat Topology

namespace LGT.OneLink

variable {N : ℕ}

/-! ### The exponential series -/

section Series

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

set_option maxHeartbeats 480000 in
-- The uniform estimate compares the integral with a product of two exponential series.
/-- Termwise integration of a double exponential series. -/
theorem hasSum_integral_exp {f k : G → ℂ} (hf : Continuous f) (hk : Continuous k) (α β : ℂ) :
    HasSum (fun p : ℕ × ℕ ↦ α ^ p.1 * β ^ p.2 / (p.1 ! * p.2 !) *
        ∫ g, f g ^ p.1 * k g ^ p.2 ∂μ)
      (∫ g, Complex.exp (α * f g + β * k g) ∂μ) := by
  obtain ⟨Rf, hRf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Rk, hRk⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  let R : ℝ := |Rf| + |Rk|
  have hR : 0 ≤ R := by positivity
  have hfR (g : G) : ‖f g‖ ≤ R := (hRf g trivial).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hkR (g : G) : ‖k g‖ ≤ R := (hRk g trivial).trans
    ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  let F : ℕ × ℕ → G → ℂ := fun p g ↦
    α ^ p.1 * β ^ p.2 / (p.1 ! * p.2 !) * (f g ^ p.1 * k g ^ p.2)
  have hFc (p) : Continuous (F p) := continuous_const.mul ((hf.pow _).mul (hk.pow _))
  have hFi (p) : Integrable (F p) μ := integrable_of_continuous' μ (hFc p)
  have hbound (p : ℕ × ℕ) (g : G) : ‖F p g‖ ≤
      (‖α‖ * R) ^ p.1 / p.1 ! * ((‖β‖ * R) ^ p.2 / p.2 !) := by
    have h1 := hfR g
    have h2 := hkR g
    simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    calc ‖α‖ ^ p.1 * ‖β‖ ^ p.2 / (p.1 ! * p.2 !) * (‖f g‖ ^ p.1 * ‖k g‖ ^ p.2)
        ≤ ‖α‖ ^ p.1 * ‖β‖ ^ p.2 / (p.1 ! * p.2 !) * (R ^ p.1 * R ^ p.2) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; field_simp
  have hmaj : Summable fun p : ℕ × ℕ ↦
      (‖α‖ * R) ^ p.1 / p.1 ! * ((‖β‖ * R) ^ p.2 / p.2 !) :=
    (Real.summable_pow_div_factorial _).mul_of_nonneg (Real.summable_pow_div_factorial _)
      (fun _ ↦ by positivity) fun _ ↦ by positivity
  have hsum : Summable fun p ↦ ∫ g, ‖F p g‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun p ↦ integral_nonneg fun g ↦ norm_nonneg _)
      (fun p ↦ ?_) hmaj
    calc ∫ g, ‖F p g‖ ∂μ
        ≤ ∫ _g : G, (‖α‖ * R) ^ p.1 / p.1 ! * ((‖β‖ * R) ^ p.2 / p.2 !) ∂μ :=
          integral_mono (hFi p).norm (integrable_const _) (hbound p)
      _ = _ := by simp
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  have e1 (p : ℕ × ℕ) : ∫ g, F p g ∂μ = α ^ p.1 * β ^ p.2 / (p.1 ! * p.2 !) *
      ∫ g, f g ^ p.1 * k g ^ p.2 ∂μ := integral_const_mul _ _
  have e2 (g : G) : ∑' p, F p g = Complex.exp (α * f g + β * k g) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp (α * f g)
    have h2 := NormedSpace.expSeries_div_hasSum_exp (β * k g)
    have h3 := h1.mul h2 (by
      refine (Summable.mul_of_nonneg (f := fun n : ℕ ↦ ‖(α * f g) ^ n / (n ! : ℂ)‖)
        (g := fun n : ℕ ↦ ‖(β * k g) ^ n / (n ! : ℂ)‖)
        (NormedSpace.norm_expSeries_div_summable _) (NormedSpace.norm_expSeries_div_summable _)
        (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _).of_norm_bounded fun p ↦ ?_
      rw [norm_mul])
    rw [Complex.exp_add, Complex.exp_eq_exp_ℂ, ← h3.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp only [F, mul_pow]
    field_simp
  simp only [e1, e2] at h
  exact h

end Series

/-! ### The sum over the charge -/

/-- The powers of `Tr U` and `Tr U†` in the term `r` of the charge `q`. -/
private def powers (N : ℕ) (p : ℤ × ℕ) : ℕ × ℕ :=
  if 0 ≤ p.1 then (p.2 + p.1.natAbs * N, p.2) else (p.2, p.2 + p.1.natAbs * N)

private theorem powers_injective (hN : 0 < N) : Function.Injective (powers N) := by
  rintro ⟨q, r⟩ ⟨q', r'⟩ h
  have key (a b : ℕ) (h : a * N = b * N) : a = b := Nat.eq_of_mul_eq_mul_right hN h
  have pos (q : ℤ) (hq : ¬ 0 ≤ q) : 0 < q.natAbs * N := Nat.mul_pos (by omega) hN
  simp only [powers] at h
  split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h ⊢
  · have := key q.natAbs q'.natAbs (by omega)
    omega
  · have := pos q' h2
    omega
  · have := pos q h1
    omega
  · have := key q.natAbs q'.natAbs (by omega)
    omega

private theorem mem_range_powers {a b : ℕ} (h : a ≡ b [MOD N]) : (a, b) ∈ Set.range (powers N) := by
  rcases le_total b a with hle | hle
  · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
    refine ⟨((m : ℤ), b), ?_⟩
    simp only [powers, Int.natAbs_natCast, Int.natCast_nonneg, ite_true, Prod.mk.injEq, and_true]
    rw [mul_comm]; omega
  · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp h
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · refine ⟨(0, b), ?_⟩
      subst h0
      simp only [powers, le_refl, ite_true, Int.natAbs_zero, zero_mul, add_zero, Prod.mk.injEq,
        and_true]
      omega
    · refine ⟨(-(m : ℤ), a), ?_⟩
      have hneg : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
      simp only [powers, hneg, ite_false, Int.natAbs_neg, Int.natAbs_natCast, Prod.mk.injEq,
        true_and]
      rw [mul_comm]; omega

/-- The sum over `r` at a fixed charge. -/
private theorem hasSum_charge (h m : ℝ) (q : ℤ) : HasSum (fun r : ℕ ↦
    (N * h / 2 : ℝ) ^ (2 * r + q.natAbs * N) * Real.exp (N * m * q) /
      (r ! * (r + q.natAbs * N)!) * coeffQ N r q.natAbs) (sunTerm N h m q) := by
  have h1 := ((seriesHt_mem_entire N q.natAbs ((N : ℝ) ^ 2 * (h ^ 2 / 4))).of_norm.hasSum).mul_left
    ((N * h / 2 : ℝ) ^ (q.natAbs * N) * Real.exp (N * m * q) * coeffA N q.natAbs)
  have e : (N * h / 2 : ℝ) ^ (q.natAbs * N) * Real.exp (N * m * q) * coeffA N q.natAbs *
      ∑' r, PowerSeries.coeff r (seriesHt N q.natAbs) * ((N : ℝ) ^ 2 * (h ^ 2 / 4)) ^ r =
      sunTerm N h m q := by
    rw [sunTerm, evalR_seriesH]; rfl
  rw [e] at h1
  refine h1.congr_fun fun r ↦ ?_
  have e2 : ((N : ℝ) ^ 2 * (h ^ 2 / 4)) ^ r = (N * h / 2 : ℝ) ^ (2 * r) := by
    rw [pow_mul]; congr 1; ring
  rw [coeffQ_eq, seriesHt, PowerSeries.coeff_mk, e2, pow_add]
  have h2 : ((r + q.natAbs * N)! : ℝ) ≠ 0 := by positivity
  field_simp

section General

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- An integral of exponential type with the moments `Q_N(r, q)` of the trace over `SU(N)` is the
sum over the charge. -/
theorem integral_exp_eq_sunSeries_of_moments (hN : 0 < N) {f k : G → ℂ} (hf : Continuous f)
    (hk : Continuous k)
    (hM0 : ∀ a b : ℕ, ¬ a ≡ b [MOD N] → ∫ g, f g ^ a * k g ^ b ∂μ = 0)
    (hM1 : ∀ r q : ℕ, ∫ g, f g ^ (r + q * N) * k g ^ r ∂μ = (coeffQ N r q : ℂ))
    (hM2 : ∀ r q : ℕ, ∫ g, f g ^ r * k g ^ (r + q * N) ∂μ = (coeffQ N r q : ℂ)) (h m : ℝ) :
    ∫ g, Complex.exp ((N * h / 2 : ℝ) * (Real.exp m * f g + Real.exp (-m) * k g)) ∂μ =
      (sunSeries N h m : ℂ) := by
  set c : ℝ := N * h / 2 with hc
  have h1 := hasSum_integral_exp μ hf hk ((c * Real.exp m : ℝ) : ℂ) ((c * Real.exp (-m) : ℝ) : ℂ)
  have e0 (g : G) : Complex.exp (((c * Real.exp m : ℝ) : ℂ) * f g +
      ((c * Real.exp (-m) : ℝ) : ℂ) * k g) =
      Complex.exp ((c : ℂ) * (Real.exp m * f g + Real.exp (-m) * k g)) := by
    congr 1; push_cast; ring
  simp only [e0] at h1
  -- only `a ≡ b` modulo `N` contributes
  rw [← (powers_injective hN).hasSum_iff (fun p hp ↦ by
    have : ¬ p.1 ≡ p.2 [MOD N] := fun h ↦ hp (mem_range_powers h)
    rw [hM0 _ _ this, mul_zero])] at h1
  -- the terms
  have hterm (q : ℤ) (r : ℕ) : ((fun p : ℕ × ℕ ↦ ((c * Real.exp m : ℝ) : ℂ) ^ p.1 *
      ((c * Real.exp (-m) : ℝ) : ℂ) ^ p.2 / (p.1 ! * p.2 !) *
        ∫ g, f g ^ p.1 * k g ^ p.2 ∂μ) ∘ powers N) (q, r) =
      ((c ^ (2 * r + q.natAbs * N) * Real.exp (N * m * q) /
        (r ! * (r + q.natAbs * N)!) * coeffQ N r q.natAbs : ℝ) : ℂ) := by
    have hexp (n : ℕ) (x : ℝ) : Real.exp x ^ n = Real.exp (n * x) := (Real.exp_natCast_mul n x).symm
    by_cases hq : 0 ≤ q
    · have eq : ((q.natAbs : ℕ) : ℝ) = q := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hq)]
      have e1 : (c * Real.exp m) ^ (r + q.natAbs * N) * (c * Real.exp (-m)) ^ r =
          c ^ (2 * r + q.natAbs * N) * Real.exp (N * m * q) := by
        have : Real.exp (((r + q.natAbs * N : ℕ) : ℝ) * m) * Real.exp ((r : ℝ) * -m) =
            Real.exp (N * m * q) := by
          rw [← Real.exp_add]; congr 1; push_cast; rw [eq]; ring
        rw [mul_pow, mul_pow, hexp, hexp, ← this]; ring
      simp only [Function.comp_apply, powers, hq, ite_true, hM1]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, e1]
      push_cast
      ring
    · have eq : ((q.natAbs : ℕ) : ℝ) = -q := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast not_le.mp hq)]
      have e1 : (c * Real.exp m) ^ r * (c * Real.exp (-m)) ^ (r + q.natAbs * N) =
          c ^ (2 * r + q.natAbs * N) * Real.exp (N * m * q) := by
        have : Real.exp ((r : ℝ) * m) * Real.exp (((r + q.natAbs * N : ℕ) : ℝ) * -m) =
            Real.exp (N * m * q) := by
          rw [← Real.exp_add]; congr 1; push_cast; rw [eq]; ring
        rw [mul_pow, mul_pow, hexp, hexp, ← this]; ring
      simp only [Function.comp_apply, powers, hq, ite_false, hM2]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, e1]
      push_cast
      ring
  have h2 := h1.prod_fiberwise fun q ↦
    ((Complex.hasSum_ofReal.mpr (hasSum_charge (N := N) h m q)).congr_fun fun r ↦ by
      rw [hterm q r])
  rw [sunSeries, Complex.ofReal_tsum, h2.tsum_eq]

end General

section Haar

variable [MeasurableSpace (SUN N)] [BorelSpace (SUN N)] (μ : Measure (SUN N))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **The `SU(N)` one-link integral**: equation `Z_quark` of arXiv:2008.00773 at `C = 1` equals
equation `SUN_integral_1`. -/
theorem integral_exp_eq_sunSeries (hN : 0 < N) (h m : ℝ) :
    ∫ g : SUN N, Complex.exp ((N * h / 2 : ℝ) * (Real.exp m * (incl N g).trace +
      Real.exp (-m) * star (incl N g).trace)) ∂μ = (sunSeries N h m : ℂ) := by
  have htr : Continuous fun g : SUN N ↦ (incl N g).trace := continuous_incl.matrix_trace
  refine integral_exp_eq_sunSeries_of_moments μ hN htr
    (k := fun g ↦ star (incl N g).trace) (continuous_star.comp htr) (fun a b hab ↦ ?_)
    (fun r q ↦ ?_) (fun r q ↦ ?_) h m
  · simpa only [star_pow] using integral_trace_pow_eq_zero μ hN hab
  · simpa only [star_pow] using integral_trace_pow μ hN r q
  · have h2 := congrArg star (integral_trace_pow μ hN r q)
    rw [Complex.star_def, ← integral_conj, Complex.conj_ofReal] at h2
    rw [← h2]
    congr 1
    funext g
    simp only [map_mul, map_pow, Complex.star_def, Complex.conj_conj]
    exact mul_comm _ _

/-- The integral at `μ = 0`, with a positive integrand. -/
theorem integral_exp_re_eq_sunSeries (hN : 0 < N) (h : ℝ) :
    ∫ g : SUN N, Real.exp (N * h * (incl N g).trace.re) ∂μ = sunSeries N h 0 := by
  have h1 := integral_exp_eq_sunSeries μ hN h 0
  have e (g : SUN N) : Complex.exp ((N * h / 2 : ℝ) * (Real.exp 0 * (incl N g).trace +
      Real.exp (-0) * star (incl N g).trace)) = (Real.exp (N * h * (incl N g).trace.re) : ℂ) := by
    have h2 : (incl N g).trace + star (incl N g).trace = ((2 * (incl N g).trace.re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
    rw [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, one_mul, h2, Complex.ofReal_exp]
    congr 1
    push_cast; ring
  simp only [e] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

end Haar

/-! ### The unitary group -/

section Unitary

/-- The inclusion of `U(N)` in the matrices. -/
noncomputable def inclU (N : ℕ) : unitaryGroup (Fin N) ℂ →* Matrix (Fin N) (Fin N) ℂ :=
  (unitaryGroup (Fin N) ℂ).subtype

variable (μ : Measure (unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem continuous_inclU : Continuous (inclU N) := continuous_subtypeVal

theorem inclU_mem (g) : inclU N g ∈ unitaryGroup (Fin N) ℂ := g.2

theorem hasFullCommutant_inclU : HasFullCommutant (inclU N) :=
  fun _ _ hX U hU ↦ hX ⟨U, hU⟩

omit [IsProbabilityMeasure μ] in
/-- The moments with `a ≠ b` of two functions of opposite charge under the center of `U(N)`
vanish. -/
theorem integral_pow_mul_pow_U_eq_zero {f k : unitaryGroup (Fin N) ℂ → ℂ}
    (hf : ∀ (c g) (ζ : ℂ), inclU N c = ζ • 1 → f (c * g) = ζ * f g)
    (hk : ∀ (c g) (ζ : ℂ), inclU N c = ζ • 1 → k (c * g) = star ζ * k g)
    {a b : ℕ} (hab : a ≠ b) : ∫ g, f g ^ a * k g ^ b ∂μ = 0 := by
  -- multiplication by a root of unity of order `a + b + 1`
  have hn : a + b + 1 ≠ 0 := by omega
  have hprim := Complex.isPrimitiveRoot_exp (a + b + 1) hn
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((a + b + 1 : ℕ) : ℂ))
  have hζN : ζ ^ (a + b + 1) = 1 := hprim.pow_eq_one
  have hζ1 : ‖ζ‖ = 1 := by
    have h1 := congrArg norm hζN
    rw [norm_pow, norm_one] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp h1
  have hζζ : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ1]; simp
  have hc : ζ • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ := by
    rw [mem_unitaryGroup_iff]
    simp only [star_smul, star_one, smul_mul_smul_comm, hζζ, mul_one, one_smul]
  set I := ∫ g, f g ^ a * k g ^ b ∂μ with hI
  have h1 : I = ζ ^ a * star ζ ^ b * I := by
    have h2 := integral_mul_left_eq_self (μ := μ)
      (fun g ↦ f g ^ a * k g ^ b) ⟨ζ • 1, hc⟩
    calc I = _ := h2.symm
      _ = ζ ^ a * star ζ ^ b * I := by
        rw [hI, ← integral_const_mul]
        congr 1
        funext g
        rw [hf ⟨ζ • 1, hc⟩ g ζ rfl, hk ⟨ζ • 1, hc⟩ g ζ rfl, mul_pow, mul_pow]
        ring
  have hne : ζ ^ a * star ζ ^ b ≠ 1 := by
    intro h2
    have h3 : ζ ^ a = ζ ^ b := by
      have h4 : star ζ ^ b * ζ ^ b = 1 := by rw [← mul_pow, mul_comm, hζζ, one_pow]
      calc ζ ^ a = ζ ^ a * (star ζ ^ b * ζ ^ b) := by rw [h4, mul_one]
        _ = ζ ^ b := by rw [← mul_assoc, h2, one_mul]
    exact hab (hprim.pow_inj (by omega) (by omega) h3)
  have h5 : (ζ ^ a * star ζ ^ b - 1) * I = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hne)

omit [μ.IsMulLeftInvariant] in
/-- An integral of exponential type with the moments `δ_{ab} Q_N(a, 0)` of the trace over `U(N)`
is the term of charge zero. -/
theorem integral_exp_eq_unValue_of_moments {f k : unitaryGroup (Fin N) ℂ → ℂ} (hf : Continuous f)
    (hk : Continuous k) (hM0 : ∀ a b : ℕ, a ≠ b → ∫ g, f g ^ a * k g ^ b ∂μ = 0)
    (hM1 : ∀ r : ℕ, ∫ g, f g ^ r * k g ^ r ∂μ = (coeffQ N r 0 : ℂ)) (h m : ℝ) :
    ∫ g, Complex.exp ((N * h / 2 : ℝ) * (Real.exp m * f g + Real.exp (-m) * k g)) ∂μ =
      (unValue N h : ℂ) := by
  set c : ℝ := N * h / 2 with hc
  have h1 := hasSum_integral_exp μ hf hk ((c * Real.exp m : ℝ) : ℂ) ((c * Real.exp (-m) : ℝ) : ℂ)
  have e0 (g) : Complex.exp (((c * Real.exp m : ℝ) : ℂ) * f g +
      ((c * Real.exp (-m) : ℝ) : ℂ) * k g) =
      Complex.exp ((c : ℂ) * (Real.exp m * f g + Real.exp (-m) * k g)) := by
    congr 1; push_cast; ring
  simp only [e0] at h1
  have hinj : Function.Injective fun r : ℕ ↦ (r, r) := fun a b h ↦ congrArg Prod.fst h
  rw [← hinj.hasSum_iff (fun p hp ↦ by
    have : p.1 ≠ p.2 := fun h ↦ hp ⟨p.1, Prod.ext rfl h⟩
    rw [hM0 _ _ this, mul_zero])] at h1
  have h2 := Complex.hasSum_ofReal.mpr (hasSum_charge (N := N) h 0 0)
  rw [sunTerm_zero] at h2
  refine h1.unique (h2.congr_fun fun r ↦ ?_)
  have e1 : (c * Real.exp m) ^ r * (c * Real.exp (-m)) ^ r = c ^ (2 * r) := by
    rw [← mul_pow, mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← sq,
      pow_mul]
  simp only [Function.comp_apply, hM1]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, e1]
  simp [hc]

/-- **The `U(N)` one-link integral** is the term of charge zero, for every `μ`. -/
theorem integral_exp_eq_unValue (h m : ℝ) :
    ∫ g, Complex.exp ((N * h / 2 : ℝ) * (Real.exp m * (inclU N g).trace +
      Real.exp (-m) * star (inclU N g).trace)) ∂μ = (unValue N h : ℂ) := by
  have hcont : Continuous fun g ↦ (inclU N g).trace :=
    (continuous_inclU (N := N)).matrix_trace
  have htr (c g) (ζ : ℂ) (h : inclU N c = ζ • 1) :
      (inclU N (c * g)).trace = ζ * (inclU N g).trace := by
    rw [map_mul, h, smul_mul_assoc, Matrix.one_mul, trace_smul, smul_eq_mul]
  refine integral_exp_eq_unValue_of_moments μ hcont (k := fun g ↦ star (inclU N g).trace)
    (continuous_star.comp hcont) (fun a b hab ↦ integral_pow_mul_pow_U_eq_zero μ htr
      (fun c g ζ h ↦ by rw [htr c g ζ h, star_mul']) hab) (fun r ↦ ?_) h m
  have h3 := integral_trace_pow_of μ continuous_inclU inclU_mem hasFullCommutant_inclU r 0
    fun g ↦ pow_zero _
  rw [zero_mul, add_zero] at h3
  simpa only [star_pow] using h3

/-- The `U(N)` integral at `μ = 0`, with a positive integrand. -/
theorem integral_exp_re_eq_unValue (h : ℝ) :
    ∫ g, Real.exp (N * h * (inclU N g).trace.re) ∂μ = unValue N h := by
  have h1 := integral_exp_eq_unValue μ h 0
  have e (g) : Complex.exp ((N * h / 2 : ℝ) * (Real.exp 0 * (inclU N g).trace +
      Real.exp (-0) * star (inclU N g).trace)) = (Real.exp (N * h * (inclU N g).trace.re) : ℂ) := by
    have h2 : (inclU N g).trace + star (inclU N g).trace =
        ((2 * (inclU N g).trace.re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
    rw [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, one_mul, h2, Complex.ofReal_exp]
    congr 1
    push_cast; ring
  simp only [e] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

end Unitary

/-! ### The large-`N` limits of the Haar integrals -/

section Limits

variable {h : ℝ}

/-- The real part of the `SU(N)` integral at `A = e^m`, `B = e^{-m}`; the integral is real by
`LGT.OneLink.integral_exp_eq_sunSeries`. -/
theorem tendsto_log_integral_SU (hh : 0 < h) (m : ℝ)
    [∀ N, MeasurableSpace (SUN N)] [∀ N, BorelSpace (SUN N)] (μ : ∀ N, Measure (SUN N))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun N : ℕ ↦ Real.log (∫ g : SUN N, Complex.exp ((N * h / 2 : ℝ) *
      (Real.exp m * (incl N g).trace + Real.exp (-m) * star (incl N g).trace)) ∂(μ N)).re /
        (N : ℝ) ^ 2) atTop (𝓝 (freeEnergy h m)) := by
  refine (tendsto_log_sunSeries hh m).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [integral_exp_eq_sunSeries (μ N) hN, Complex.ofReal_re]

/-- The large-`N` limit of the `U(N)` integral. -/
theorem tendsto_log_integral_U (hh : 0 < h) (μ : ∀ N, Measure (unitaryGroup (Fin N) ℂ))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun N : ℕ ↦ Real.log (∫ g, Real.exp (N * h * (inclU N g).trace.re) ∂(μ N)) /
      (N : ℝ) ^ 2) atTop (𝓝 (freeEnergy h 0)) := by
  simp only [integral_exp_re_eq_unValue]
  exact tendsto_log_unValue hh

/-- **The Gross–Witten–Wadia solution**, strong coupling: `h² / 4` for `0 < h < 1`. -/
theorem tendsto_log_integral_U_of_lt (hh : 0 < h) (h1 : h < 1)
    (μ : ∀ N, Measure (unitaryGroup (Fin N) ℂ))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun N : ℕ ↦ Real.log (∫ g, Real.exp (N * h * (inclU N g).trace.re) ∂(μ N)) /
      (N : ℝ) ^ 2) atTop (𝓝 (h ^ 2 / 4)) :=
  freeEnergy_zero_of_lt hh h1 ▸ tendsto_log_integral_U hh μ

/-- **The Gross–Witten–Wadia solution**, weak coupling: `h - ½ log h - ¾` for `h ≥ 1`. -/
theorem tendsto_log_integral_U_of_ge (h1 : 1 ≤ h) (μ : ∀ N, Measure (unitaryGroup (Fin N) ℂ))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun N : ℕ ↦ Real.log (∫ g, Real.exp (N * h * (inclU N g).trace.re) ∂(μ N)) /
      (N : ℝ) ^ 2) atTop (𝓝 (h - Real.log h / 2 - 3 / 4)) :=
  freeEnergy_zero_of_ge h1 ▸ tendsto_log_integral_U (one_pos.trans_le h1) μ

end Limits

end LGT.OneLink

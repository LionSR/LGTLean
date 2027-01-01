/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.DetCondition
import LGTLean.Examples.OneLink.HaarIntegral
import LGTLean.Examples.OneLink.SourceShift

/-!
# The one-link integrals with sources `A = e^μ C`, `B = e^{-μ} C⁻¹`

For the Haar measures of `SU(N)` and `U(N)` and every matrix `C` with `det C = d > 0`,

* `∫_{SU(N)} exp[(N h / 2) (e^μ Tr(C U) + e^{-μ} Tr(U† C⁻¹))] dU` is the source's series
  `SUN_integral_1` of arXiv:2008.00773 at `μ + N⁻¹ log d`
  (`LGT.OneLink.integral_exp_source_eq_sunSeries`), the rule stated there before equation
  `SUN_integral`;
* the same integral over `U(N)` does not depend on `C` and `μ`
  (`LGT.OneLink.integral_exp_source_eq_unValue`).

**The conjecture on `Re A = Re B`.** At `A = diag(2, 1/2, 2, 1/2, …)`, `B = A⁻¹`, where
`Re A ≠ Re B`, the two integrals have the same limit of `N⁻² log Z` for every `h > 0`
(`LGT.OneLink.tendsto_log_integral_alt_SU`, `LGT.OneLink.tendsto_log_integral_alt_U`). If
`μ + N⁻¹ log det C = ν` for all large `N`, the two limits are `freeEnergy h ν` and `freeEnergy h 0`
(`LGT.OneLink.tendsto_log_integral_source_SU`, `LGT.OneLink.tendsto_log_integral_source_U`), which
agree for all `h > 0` exactly if `ν = 0` (`LGT.OneLink.forall_freeEnergy_eq_iff`).

Nor is `Re A = Re B` sufficient: at `A = i e^μ`, `B = -i e^{-μ}` both real parts vanish, and along
`N = 4 n` the limits are `freeEnergy h μ` and `freeEnergy h 0`
(`LGT.OneLink.tendsto_log_integral_I_SU`, `LGT.OneLink.tendsto_log_integral_I_U`), which differ for
`h ≥ 1`, `μ ≠ 0`.
-/

open Finset Matrix MeasureTheory TensorPower Filter

open scoped Nat Topology

namespace LGT.OneLink

variable {N : ℕ}

private theorem star_trace_mul (C U : Matrix (Fin N) (Fin N) ℂ) :
    star (C * U).trace = (Uᴴ * Cᴴ).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul]

section SU

variable [MeasurableSpace (SUN N)] [BorelSpace (SUN N)] (μ : Measure (SUN N))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Sources of determinant one drop out of the `SU(N)` integral. -/
theorem integral_exp_source_eq_sunSeries_of_det (hN : 0 < N) {C C' : Matrix (Fin N) (Fin N) ℂ}
    (hCC : C * C' = 1) (hC : C.det = 1) (h m : ℝ) :
    ∫ g : SUN N, Complex.exp ((N * h / 2 : ℝ) * (Real.exp m * (C * incl N g).trace +
      Real.exp (-m) * ((incl N g)ᴴ * C').trace)) ∂μ = (sunSeries N h m : ℂ) := by
  have hf : Continuous fun g : SUN N ↦ (C * incl N g).trace :=
    (continuous_const.matrix_mul continuous_incl).matrix_trace
  have hk : Continuous fun g : SUN N ↦ ((incl N g)ᴴ * C').trace :=
    (continuous_incl.matrix_conjTranspose.matrix_mul continuous_const).matrix_trace
  have hdet (q : ℕ) (g : SUN N) : (incl N g).det ^ q = 1 := by rw [det_incl, one_pow]
  refine integral_exp_eq_sunSeries_of_moments μ hN hf hk (fun a b hab ↦ ?_)
    (fun r q ↦ ?_) (fun r q ↦ ?_) h m
  · refine integral_pow_mul_pow_eq_zero μ hN (f := fun g ↦ (C * incl N g).trace)
      (k := fun g ↦ ((incl N g)ᴴ * C').trace) (fun c g ζ hc ↦ ?_) (fun c g ζ hc ↦ ?_) hab
    · simp only [map_mul, hc, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, trace_smul,
        smul_eq_mul]
    · simp only [map_mul, hc, smul_mul_assoc, Matrix.one_mul, conjTranspose_smul, trace_smul,
        smul_eq_mul]
  · exact integral_source_pow μ continuous_incl incl_mem (hasFullCommutant_incl hN) hCC r q
      (hdet q) (by rw [hC, one_pow])
  · have h1 : C'ᴴ * Cᴴ = 1 := by rw [← conjTranspose_mul, hCC, conjTranspose_one]
    have h2 : (C'ᴴ).det = 1 := by
      have h3 := congrArg Matrix.det hCC
      rw [det_mul, hC, one_mul, det_one] at h3
      rw [det_conjTranspose, h3, star_one]
    have h4 := congrArg star (integral_source_pow μ continuous_incl incl_mem
      (hasFullCommutant_incl hN) h1 r q (hdet q) (by rw [h2, one_pow]))
    rw [Complex.star_def, ← integral_conj, Complex.conj_ofReal] at h4
    rw [← h4]
    congr 1
    funext g
    rw [← Complex.star_def, star_mul', star_pow, star_pow, star_trace_mul,
      ← star_trace_mul C, star_star, conjTranspose_conjTranspose, mul_comm]

/-- **The `SU(N)` integral at `A = e^m C`, `B = e^{-m} C⁻¹`** depends on `C` only through
`m + N⁻¹ log det C`. -/
theorem integral_exp_source_eq_sunSeries (hN : 0 < N) {C C' : Matrix (Fin N) (Fin N) ℂ}
    (hCC : C * C' = 1) {d : ℝ} (hd : 0 < d) (hC : C.det = d) (h m : ℝ) :
    ∫ g : SUN N, Complex.exp ((N * h / 2 : ℝ) * (Real.exp m * (C * incl N g).trace +
      Real.exp (-m) * ((incl N g)ᴴ * C').trace)) ∂μ =
        (sunSeries N h (m + Real.log d / N) : ℂ) := by
  set s : ℝ := Real.exp (Real.log d / N) with hs
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hsN : s ^ N = d := by
    rw [hs, ← Real.exp_natCast_mul, mul_div_cancel₀ _ (by positivity), Real.exp_log hd]
  have h1 : ((s : ℂ)⁻¹ • C) * ((s : ℂ) • C') = 1 := by
    rw [smul_mul_smul_comm, hCC, inv_mul_cancel₀ hs0, one_smul]
  have h2 : ((s : ℂ)⁻¹ • C).det = 1 := by
    rw [det_smul, Fintype.card_fin, hC, ← hsN, Complex.ofReal_pow, ← mul_pow,
      inv_mul_cancel₀ hs0, one_pow]
  rw [← integral_exp_source_eq_sunSeries_of_det μ hN h1 h2 h (m + Real.log d / N)]
  apply integral_congr_ae
  filter_upwards with g
  have e1 : Real.exp (m + Real.log d / N) = Real.exp m * s := Real.exp_add _ _
  have e2 : Real.exp (-(m + Real.log d / N)) = Real.exp (-m) * s⁻¹ := by
    rw [neg_add, Real.exp_add, hs, Real.exp_neg (Real.log d / N)]
  rw [e1, e2]
  simp only [smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv]
  refine congrArg Complex.exp (congrArg (_ * ·) ?_)
  field_simp

end SU

section Unitary

variable (μ : Measure (unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **The `U(N)` integral at `A = e^m C`, `B = e^{-m} C⁻¹`** depends neither on `C` nor on `m`. -/
theorem integral_exp_source_eq_unValue {C C' : Matrix (Fin N) (Fin N) ℂ} (hCC : C * C' = 1)
    (h m : ℝ) :
    ∫ g, Complex.exp ((N * h / 2 : ℝ) * (Real.exp m * (C * inclU N g).trace +
      Real.exp (-m) * ((inclU N g)ᴴ * C').trace)) ∂μ = (unValue N h : ℂ) := by
  have hf : Continuous fun g ↦ (C * inclU N g).trace :=
    (continuous_const.matrix_mul continuous_inclU).matrix_trace
  have hk : Continuous fun g ↦ ((inclU N g)ᴴ * C').trace :=
    (continuous_inclU.matrix_conjTranspose.matrix_mul continuous_const).matrix_trace
  refine integral_exp_eq_unValue_of_moments μ hf hk (fun a b hab ↦ ?_) (fun r ↦ ?_) h m
  · refine integral_pow_mul_pow_U_eq_zero μ (f := fun g ↦ (C * inclU N g).trace)
      (k := fun g ↦ ((inclU N g)ᴴ * C').trace) (fun c g ζ hc ↦ ?_) (fun c g ζ hc ↦ ?_) hab
    · simp only [map_mul, hc, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, trace_smul,
        smul_eq_mul]
    · simp only [map_mul, hc, smul_mul_assoc, Matrix.one_mul, conjTranspose_smul, trace_smul,
        smul_eq_mul]
  · have h1 := integral_source_pow μ continuous_inclU inclU_mem hasFullCommutant_inclU hCC r 0
      (fun _ ↦ pow_zero _) (pow_zero _)
    simpa only [zero_mul, add_zero] using h1

end Unitary

/-! ### Large `N` -/

section Limits

variable {h : ℝ}

/-- The large-`N` limit over `SU(N)` at `A = e^m C`, `B = e^{-m} C⁻¹`, if `m + N⁻¹ log det C = ν`
for all large `N`. -/
theorem tendsto_log_integral_source_SU (hh : 0 < h) {m ν : ℝ}
    {C C' : ∀ N, Matrix (Fin N) (Fin N) ℂ} (hCC : ∀ N, C N * C' N = 1) {d : ℕ → ℝ}
    (hd : ∀ N, 0 < d N) (hC : ∀ N, (C N).det = d N)
    (hν : ∀ᶠ N : ℕ in atTop, m + Real.log (d N) / N = ν)
    [∀ N, MeasurableSpace (SUN N)] [∀ N, BorelSpace (SUN N)] (μ : ∀ N, Measure (SUN N))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun N : ℕ ↦ Real.log (∫ g : SUN N, Complex.exp ((N * h / 2 : ℝ) *
      (Real.exp m * (C N * incl N g).trace + Real.exp (-m) * ((incl N g)ᴴ * C' N).trace))
        ∂(μ N)).re / (N : ℝ) ^ 2) atTop (𝓝 (freeEnergy h ν)) := by
  refine (tendsto_log_sunSeries hh ν).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hν] with N hN h1
  rw [integral_exp_source_eq_sunSeries (μ N) hN (hCC N) (hd N) (hC N), Complex.ofReal_re, h1]

/-- The large-`N` limit over `U(N)` at `A = e^m C`, `B = e^{-m} C⁻¹`. -/
theorem tendsto_log_integral_source_U (hh : 0 < h) (m : ℝ)
    {C C' : ∀ N, Matrix (Fin N) (Fin N) ℂ} (hCC : ∀ N, C N * C' N = 1)
    (μ : ∀ N, Measure (unitaryGroup (Fin N) ℂ))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun N : ℕ ↦ Real.log (∫ g, Complex.exp ((N * h / 2 : ℝ) *
      (Real.exp m * (C N * inclU N g).trace + Real.exp (-m) * ((inclU N g)ᴴ * C' N).trace))
        ∂(μ N)).re / (N : ℝ) ^ 2) atTop (𝓝 (freeEnergy h 0)) := by
  simp only [integral_exp_source_eq_unValue _ (hCC _), Complex.ofReal_re]
  exact tendsto_log_unValue hh

/-- The matrix `diag(2, 1/2, 2, 1/2, …)`. -/
noncomputable def altMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun i ↦ (altEigenvalue i : ℂ)

/-- The matrix `diag(1/2, 2, 1/2, 2, …)`. -/
noncomputable def altMatrixInv (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun i ↦ ((altEigenvalue i)⁻¹ : ℂ)

theorem altMatrix_mul_inv (N : ℕ) : altMatrix N * altMatrixInv N = 1 := by
  have h0 (i : ℕ) : (altEigenvalue i : ℂ) ≠ 0 := by
    rw [altEigenvalue]; split_ifs <;> norm_num
  rw [altMatrix, altMatrixInv, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (h0 i)

theorem det_altMatrix (m : ℕ) : (altMatrix (2 * m)).det = 1 := by
  rw [altMatrix, det_diagonal, ← Complex.ofReal_prod, prod_altEigenvalue, Complex.ofReal_one]

/-- Here `Re A ≠ Re B`: every diagonal entry differs. -/
theorem re_altMatrix_ne (N : ℕ) (i : Fin N) :
    (altMatrix N i i).re ≠ (altMatrixInv N i i).re := by
  rw [altMatrix, altMatrixInv, diagonal_apply_eq, diagonal_apply_eq, ← Complex.ofReal_inv,
    Complex.ofReal_re, Complex.ofReal_re]
  exact altEigenvalue_ne_inv i

/-- **`Re A = Re B` is not necessary**, `SU(N)` side, `N = 2 m`: the limit at
`A = diag(2, 1/2, …)`, `B = A⁻¹` is the `U(N)` limit
`LGT.OneLink.tendsto_log_integral_alt_U` for every `h > 0`. -/
theorem tendsto_log_integral_alt_SU (hh : 0 < h)
    [∀ N, MeasurableSpace (SUN N)] [∀ N, BorelSpace (SUN N)] (μ : ∀ N, Measure (SUN N))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun m : ℕ ↦ Real.log (∫ g : SUN (2 * m),
      Complex.exp ((((2 * m : ℕ) : ℝ) * h / 2 : ℝ) * ((altMatrix (2 * m) * incl _ g).trace +
        ((incl _ g)ᴴ * altMatrixInv (2 * m)).trace)) ∂(μ (2 * m))).re / ((2 * m : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (freeEnergy h 0)) := by
  have h2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  refine ((tendsto_log_sunSeries hh 0).comp h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h3 := integral_exp_source_eq_sunSeries_of_det (μ (2 * m)) (by omega)
    (altMatrix_mul_inv (2 * m)) (det_altMatrix m) h 0
  simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h3
  rw [h3, Complex.ofReal_re, Function.comp_apply]

/-- **`Re A = Re B` is not necessary**, `U(N)` side, `N = 2 m`. -/
theorem tendsto_log_integral_alt_U (hh : 0 < h) (μ : ∀ N, Measure (unitaryGroup (Fin N) ℂ))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun m : ℕ ↦ Real.log (∫ g,
      Complex.exp ((((2 * m : ℕ) : ℝ) * h / 2 : ℝ) * ((altMatrix (2 * m) * inclU _ g).trace +
        ((inclU _ g)ᴴ * altMatrixInv (2 * m)).trace)) ∂(μ (2 * m))).re / ((2 * m : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (freeEnergy h 0)) := by
  have h2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have h4 := (tendsto_log_integral_source_U hh 0 altMatrix_mul_inv μ).comp h2
  simpa only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, Function.comp_def] using h4

/-- **`Re A = Re B` is not sufficient**, `SU(N)` side, `N = 4 n`: at `A = i e^m`, `B = -i e^{-m}`,
where `Re A = Re B = 0`, the limit is `freeEnergy h m`. For `h ≥ 1` and `m ≠ 0` it is strictly
larger than the `U(N)` limit `LGT.OneLink.tendsto_log_integral_I_U`, by
`LGT.OneLink.freeEnergy_lt_of_one_le`. -/
theorem tendsto_log_integral_I_SU (hh : 0 < h) (m : ℝ)
    [∀ N, MeasurableSpace (SUN N)] [∀ N, BorelSpace (SUN N)] (μ : ∀ N, Measure (SUN N))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun n : ℕ ↦ Real.log (∫ g : SUN (4 * n),
      Complex.exp ((((4 * n : ℕ) : ℝ) * h / 2 : ℝ) * (Complex.I * Real.exp m * (incl _ g).trace +
        -Complex.I * Real.exp (-m) * star (incl _ g).trace)) ∂(μ (4 * n))).re /
          ((4 * n : ℕ) : ℝ) ^ 2) atTop (𝓝 (freeEnergy h m)) := by
  have h2 : Tendsto (fun n : ℕ ↦ 4 * n) atTop atTop := tendsto_id.const_mul_atTop' four_pos
  refine ((tendsto_log_sunSeries hh m).comp h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hCC : (Complex.I • (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ)) * (-Complex.I • 1) = 1 := by
    rw [smul_mul_smul_comm, Matrix.one_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hdet : (Complex.I • (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ)).det = 1 := by
    rw [det_smul, det_one, mul_one, Fintype.card_fin, pow_mul, Complex.I_pow_four, one_pow]
  have h3 := integral_exp_source_eq_sunSeries_of_det (μ (4 * n)) (by omega) hCC hdet h m
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, trace_smul,
    smul_eq_mul, trace_conjTranspose] at h3
  rw [Function.comp_apply, ← Complex.ofReal_re (sunSeries (4 * n) h m), ← h3]
  refine congrArg (fun y : ℂ ↦ Real.log y.re / ((4 * n : ℕ) : ℝ) ^ 2) ?_
  apply integral_congr_ae
  filter_upwards with g
  apply congrArg Complex.exp
  ring

/-- **`Re A = Re B` is not sufficient**, `U(N)` side. -/
theorem tendsto_log_integral_I_U (hh : 0 < h) (m : ℝ) (μ : ∀ N, Measure (unitaryGroup (Fin N) ℂ))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun N : ℕ ↦ Real.log (∫ g,
      Complex.exp ((N * h / 2 : ℝ) * (Complex.I * Real.exp m * (inclU _ g).trace +
        -Complex.I * Real.exp (-m) * star (inclU _ g).trace)) ∂(μ N)).re / (N : ℝ) ^ 2)
      atTop (𝓝 (freeEnergy h 0)) := by
  have hCC (N : ℕ) : (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) * (-Complex.I • 1) = 1 := by
    rw [smul_mul_smul_comm, Matrix.one_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  refine (tendsto_log_integral_source_U hh m hCC μ).congr fun N ↦ ?_
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, trace_smul,
    smul_eq_mul, trace_conjTranspose]
  refine congrArg (fun y : ℂ ↦ Real.log y.re / (N : ℝ) ^ 2) ?_
  apply integral_congr_ae
  filter_upwards with g
  apply congrArg Complex.exp
  ring

end Limits

end LGT.OneLink

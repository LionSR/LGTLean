/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# An integrable kernel with band-limited Fourier transform

`ManyBody.gapKernel` is the Fourier transform of `Λ ⋆ Λ`, with `Λ v = max (1 - |v|) 0`. In closed
form it is `(sin (π t) / (π t))⁴`. Its inverse Fourier transform is `Λ ⋆ Λ`, which vanishes for
`|x| ≥ 2` and is `2 / 3` at zero, and `∫ |t| ‖gapKernel t‖ dt ≤ 2 / π²`. The average of a unitary
evolution against such a kernel removes the matrix elements across a spectral gap; this is used in
`LGTLean.Net.SchriefferWolff.GeneralGapInverse`.

The file states no gauge theory and belongs in QICLean.

Source: the method is that of Bhatia, Davis and McIntosh, Linear Algebra Appl. 52 (1983) 45, where
the kernel is optimized; the present one is chosen for a short proof with explicit constants.

## Main definitions

* `ManyBody.gapKernel` — the kernel.

## Main results

* `ManyBody.integral_gapKernel`, `ManyBody.integral_gapKernel_mul_exp` — its total mass and the
  vanishing of its Fourier transform.
* `ManyBody.integral_abs_mul_norm_gapKernel_le` — its first moment.
-/

open MeasureTheory Set Real Filter
open scoped Convolution FourierTransform

namespace ManyBody

/-- The function `max (1 - |v|) 0`, with complex values. -/
private noncomputable def tent (v : ℝ) : ℂ := (max (1 - |v|) 0 : ℝ)

private theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

private theorem tent_of_nonpos {v : ℝ} (h1 : -1 ≤ v) (h2 : v ≤ 0) : tent v = 1 + v := by
  rw [tent, abs_of_nonpos h2, max_eq_left (by linarith)]
  push_cast
  ring

private theorem tent_of_nonneg {v : ℝ} (h1 : 0 ≤ v) (h2 : v ≤ 1) : tent v = 1 - v := by
  rw [tent, abs_of_nonneg h1, max_eq_left (by linarith)]
  push_cast
  ring

private theorem tent_eq_zero {v : ℝ} (h : 1 ≤ |v|) : tent v = 0 := by
  rw [tent, max_eq_right (by linarith), Complex.ofReal_zero]

private theorem norm_tent (v : ℝ) : (‖tent v‖ : ℂ) = tent v := by
  rw [tent, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]

private theorem hasCompactSupport_tent : HasCompactSupport tent :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun _ hv ↦ abs_le.mp (not_lt.mp fun h ↦ hv (tent_eq_zero h.le))

private theorem integrable_tent : Integrable tent :=
  continuous_tent.integrable_of_hasCompactSupport hasCompactSupport_tent

private theorem integral_tent_mul {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ v, tent v * f v =
      (∫ v in (-1 : ℝ)..0, (1 + v) * f v) + ∫ v in (0 : ℝ)..1, (1 - v) * f v := by
  have hc : Continuous fun v ↦ tent v * f v := continuous_tent.mul hf
  have h1 : ∫ v, tent v * f v = ∫ v in (-1 : ℝ)..1, tent v * f v := by
    refine (intervalIntegral.integral_eq_integral_of_support_subset fun v hv ↦ ?_).symm
    have h : |v| < 1 := not_le.mp fun h ↦ hv (by simp [tent_eq_zero h])
    exact ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  congr 1
  · refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    simp only [tent_of_nonpos hv.1 hv.2]
  · refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    simp only [tent_of_nonneg hv.1 hv.2]

private theorem integral_norm_tent : ∫ v, ‖tent v‖ = 1 := by
  have h : ((∫ v, ‖tent v‖ : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp_rw [norm_tent]
    have h1 := integral_tent_mul (f := fun _ ↦ 1) continuous_const
    simp only [mul_one] at h1
    rw [h1]
    have h2 : ∫ v in (-1 : ℝ)..0, (1 + (v : ℂ)) = ((∫ v in (-1 : ℝ)..0, (1 + v) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      push_cast
      rfl
    have h3 : ∫ v in (0 : ℝ)..1, (1 - (v : ℂ)) = ((∫ v in (0 : ℝ)..1, (1 - v) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      push_cast
      rfl
    rw [h2, h3, intervalIntegral.integral_add (by simp) (by simp),
      intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num [integral_id]
  exact_mod_cast h

/-- `Λ ⋆ Λ`. -/
private noncomputable def tentConv : ℝ → ℂ := tent ⋆[ContinuousLinearMap.mul ℂ ℂ] tent

private theorem tentConv_apply (x : ℝ) : tentConv x = ∫ v, tent v * tent (x - v) := rfl

private theorem continuous_tentConv : Continuous tentConv :=
  hasCompactSupport_tent.continuous_convolution_left _ continuous_tent
    integrable_tent.locallyIntegrable

private theorem integrable_tentConv : Integrable tentConv :=
  integrable_tent.integrable_convolution _ integrable_tent

private theorem tentConv_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : tentConv x = 0 := by
  rw [tentConv_apply]
  refine integral_eq_zero_of_ae (.of_forall fun v ↦ ?_)
  by_cases h : 1 ≤ |v|
  · simp [tent_eq_zero h]
  · have h1 : 1 ≤ |x - v| := by
      have := abs_sub_abs_le_abs_sub x v
      linarith [not_le.mp h]
    simp [tent_eq_zero h1]

private theorem tentConv_zero : tentConv 0 = 2 / 3 := by
  rw [tentConv_apply]
  have h0 : ∀ v : ℝ, tent (0 - v) = tent v := fun v ↦ by rw [tent, tent, zero_sub, abs_neg]
  simp_rw [h0]
  rw [integral_tent_mul continuous_tent]
  have h2 : ∫ v in (-1 : ℝ)..0, (1 + (v : ℂ)) * tent v =
      ((∫ v in (-1 : ℝ)..0, (v + 1) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    simp only [tent_of_nonpos hv.1 hv.2]
    push_cast
    ring
  have h3 : ∫ v in (0 : ℝ)..1, (1 - (v : ℂ)) * tent v =
      ((∫ v in (0 : ℝ)..1, (1 - v) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    simp only [tent_of_nonneg hv.1 hv.2]
    push_cast
    ring
  rw [h2, h3, intervalIntegral.integral_comp_add_right (fun v : ℝ ↦ v ^ 2) 1,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ 2) 1]
  norm_num [integral_pow]

/-- **A kernel with band-limited Fourier transform**: the Fourier transform of `Λ ⋆ Λ`, with
`Λ v = max (1 - |v|) 0`. -/
noncomputable def gapKernel : ℝ → ℂ := 𝓕 tentConv

private theorem gapKernel_eq (t : ℝ) : gapKernel t = 𝓕 tent t ^ 2 := by
  rw [gapKernel, tentConv, Real.fourier_mul_convolution_eq integrable_tent integrable_tent, sq]

theorem continuous_gapKernel : Continuous gapKernel :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) integrable_tentConv

private theorem norm_fourier_tent_le_one (t : ℝ) : ‖𝓕 tent t‖ ≤ 1 :=
  (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans_eq integral_norm_tent

private theorem norm_fourier_tent_le {t : ℝ} (ht : t ≠ 0) : ‖𝓕 tent t‖ ≤ ((π * t) ^ 2)⁻¹ := by
  set k : ℂ := ((-2 * π * t : ℝ) : ℂ) * Complex.I with hk
  have hk0 : k ≠ 0 := by simp [hk, ht, Real.pi_ne_zero]
  have h1 : 𝓕 tent t = ∫ v, tent v * Complex.exp (k * v) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [smul_eq_mul, hk]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have he : ∀ v : ℝ, HasDerivAt (fun v : ℝ ↦ Complex.exp (k * v)) (Complex.exp (k * v) * k) v := by
    intro v
    have h : HasDerivAt (fun v : ℝ ↦ k * (v : ℂ)) k v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul k
    exact h.cexp
  have hv : ∀ v : ℝ, HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 v := fun v ↦
    Complex.ofRealCLM.hasDerivAt (x := v)
  have hcont : Continuous fun v : ℝ ↦ Complex.exp (k * v) := by fun_prop
  have h2 : ∫ v in (-1 : ℝ)..0, (1 + (v : ℂ)) * Complex.exp (k * v) =
      1 / k - 1 / k ^ 2 + Complex.exp (-k) / k ^ 2 := by
    have hi : Continuous fun v : ℝ ↦ (1 + (v : ℂ)) * Complex.exp (k * v) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ ↦
      (1 + (v : ℂ)) * Complex.exp (k * v) / k - Complex.exp (k * v) / k ^ 2) (fun v _ ↦ by
        convert (((hv v).const_add 1).mul (he v)).div_const k |>.sub ((he v).div_const (k ^ 2))
          using 1
        field_simp
        ring) (hi.intervalIntegrable _ _)]
    simp
  have h3 : ∫ v in (0 : ℝ)..1, (1 - (v : ℂ)) * Complex.exp (k * v) =
      Complex.exp k / k ^ 2 - 1 / k - 1 / k ^ 2 := by
    have hi : Continuous fun v : ℝ ↦ (1 - (v : ℂ)) * Complex.exp (k * v) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ ↦
      (1 - (v : ℂ)) * Complex.exp (k * v) / k + Complex.exp (k * v) / k ^ 2) (fun v _ ↦ by
        convert (((hv v).const_sub 1).mul (he v)).div_const k |>.add ((he v).div_const (k ^ 2))
          using 1
        field_simp
        ring) (hi.intervalIntegrable _ _)]
    simp
    ring
  rw [h1, integral_tent_mul hcont, h2, h3]
  have h4 : 1 / k - 1 / k ^ 2 + Complex.exp (-k) / k ^ 2 +
      (Complex.exp k / k ^ 2 - 1 / k - 1 / k ^ 2) =
        (Complex.exp (-k) + Complex.exp k - 2) / k ^ 2 := by ring
  have h5 : ‖Complex.exp k‖ = 1 := by rw [hk, Complex.norm_exp_ofReal_mul_I]
  have h6 : ‖Complex.exp (-k)‖ = 1 := by
    rw [hk, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h7 : ‖k‖ ^ 2 = 4 * (π * t) ^ 2 := by
    rw [hk, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have h8 : ‖Complex.exp (-k) + Complex.exp k - 2‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans_eq ?_)
    rw [h5, h6, Complex.norm_ofNat]
    norm_num
  rw [h4, norm_div, norm_pow, h7, mul_comm (4 : ℝ), ← div_div, div_le_iff₀ (by norm_num)]
  rw [← one_div, div_mul_eq_mul_div, one_mul]
  gcongr

/-- The bound `min 1 (π t)⁻⁴` of the kernel. -/
private theorem norm_gapKernel_le (t : ℝ) : ‖gapKernel t‖ ≤ 1 := by
  rw [gapKernel_eq, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_fourier_tent_le_one t)

private theorem norm_gapKernel_le' {t : ℝ} (ht : t ≠ 0) : ‖gapKernel t‖ ≤ ((π * t) ^ 4)⁻¹ := by
  rw [gapKernel_eq, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_tent_le ht) 2).trans_eq ?_
  rw [inv_pow, ← pow_mul]

/-- The function bounding `t ‖gapKernel t‖` for `t > 0`. -/
private noncomputable def momentBound (t : ℝ) : ℝ :=
  if t ≤ π⁻¹ then t else (π ^ 4)⁻¹ * t ^ (-3 : ℝ)

private theorem integral_momentBound :
    IntegrableOn momentBound (Ioi 0) ∧ ∫ t in Ioi 0, momentBound t = (π ^ 2)⁻¹ := by
  have hπ : 0 < π⁻¹ := inv_pos.mpr Real.pi_pos
  have hu : Ioi (0 : ℝ) = Ioc 0 π⁻¹ ∪ Ioi π⁻¹ := (Ioc_union_Ioi_eq_Ioi hπ.le).symm
  have e1 : EqOn (fun t : ℝ ↦ t) momentBound (Ioc 0 π⁻¹) := fun t ht ↦ by
    rw [momentBound, ite_eq_left ht.2]
  have e2 : EqOn (fun t : ℝ ↦ (π ^ 4)⁻¹ * t ^ (-3 : ℝ)) momentBound (Ioi π⁻¹) := fun t ht ↦ by
    rw [momentBound, ite_eq_right (not_le.mpr ht)]
  have i1 : IntegrableOn momentBound (Ioc 0 π⁻¹) :=
    IntegrableOn.congr_fun (continuous_id.integrableOn_Ioc) e1 measurableSet_Ioc
  have i2 : IntegrableOn momentBound (Ioi π⁻¹) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num) hπ).const_mul _) e2
      measurableSet_Ioi
  refine ⟨hu ▸ i1.union i2, ?_⟩
  rw [hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    ← setIntegral_congr_fun measurableSet_Ioc e1, ← setIntegral_congr_fun measurableSet_Ioi e2,
    ← intervalIntegral.integral_of_le hπ.le, integral_id, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hπ]
  have h1 : (π⁻¹ : ℝ) ^ (-3 + 1 : ℝ) = π ^ 2 := by
    rw [show (-3 + 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hπ.le, Real.rpow_natCast,
      inv_pow, inv_inv]
  rw [h1]
  have := Real.pi_ne_zero
  field_simp
  norm_num

private theorem moment_le {t : ℝ} (ht : 0 < t) : t * ‖gapKernel t‖ ≤ momentBound t := by
  rw [momentBound]
  split_ifs with h
  · exact mul_le_of_le_one_right ht.le (norm_gapKernel_le t)
  · refine (mul_le_mul_of_nonneg_left (norm_gapKernel_le' ht.ne') ht.le).trans_eq ?_
    rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
    have := Real.pi_ne_zero
    field_simp

private theorem norm_gapKernel_neg (t : ℝ) : ‖gapKernel (-t)‖ = ‖gapKernel t‖ := by
  have h : 𝓕 tent (-t) = 𝓕 tent t := by
    rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    have h1 : tent (-v) = tent v := by rw [tent, tent, abs_neg]
    simp only [h1, neg_mul_neg]
  rw [gapKernel_eq, gapKernel_eq, h]

private theorem moment_eq (t : ℝ) : |t| * ‖gapKernel t‖ = |t| * ‖gapKernel |t|‖ := by
  rcases abs_choice t with h | h <;> rw [h]
  rw [norm_gapKernel_neg]

theorem integrable_abs_mul_norm_gapKernel : Integrable fun t ↦ |t| * ‖gapKernel t‖ := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono'
    (continuous_abs.mul continuous_gapKernel.norm).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (norm_nonneg _)), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have h2 := sq_abs t
  rcases le_total |t| 1 with h | h
  · have h1 := mul_le_mul h (norm_gapKernel_le t) (norm_nonneg _) zero_le_one
    have h3 : 1 + t ^ 2 ≤ 2 := by nlinarith [abs_nonneg t]
    have h4 := mul_nonneg (abs_nonneg t) (norm_nonneg (gapKernel t))
    nlinarith
  · have h0 : 0 < |t| := by linarith
    have h1 : ‖gapKernel t‖ ≤ (|t| ^ 4)⁻¹ := by
      refine (norm_gapKernel_le' (abs_pos.mp h0)).trans ?_
      rw [mul_pow, ← Even.pow_abs (by decide : Even 4) t]
      gcongr
      exact le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    calc |t| * ‖gapKernel t‖ * (1 + t ^ 2) ≤ |t| * (|t| ^ 4)⁻¹ * (2 * |t| ^ 3) := by
          gcongr
          nlinarith [mul_nonneg (sq_nonneg |t|) (sub_nonneg.mpr h)]
      _ = 2 := by field_simp

/-- **The first moment of the kernel**: `∫ |t| ‖gapKernel t‖ dt ≤ 2 / π²`. -/
theorem integral_abs_mul_norm_gapKernel_le : ∫ t, |t| * ‖gapKernel t‖ ≤ 2 / π ^ 2 := by
  simp_rw [moment_eq]
  rw [integral_comp_abs (f := fun t ↦ t * ‖gapKernel t‖), div_eq_mul_inv]
  have h := integrable_abs_mul_norm_gapKernel.integrableOn (s := Ioi 0)
  gcongr
  rw [← integral_momentBound.2]
  refine setIntegral_mono_on (h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi) integral_momentBound.1
    measurableSet_Ioi fun t ht ↦ moment_le ht
  simp only [abs_of_pos (mem_Ioi.mp ht)]

theorem integrable_gapKernel : Integrable gapKernel := by
  have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (by simp)
  refine (h1.add integrable_abs_mul_norm_gapKernel).mono'
    continuous_gapKernel.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  change _ ≤ (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t + |t| * ‖gapKernel t‖
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem ht]
    have := mul_nonneg (abs_nonneg t) (norm_nonneg (gapKernel t))
    linarith [norm_gapKernel_le t]
  · rw [indicator_of_notMem ht, zero_add]
    have h2 : 1 ≤ |t| := le_of_not_ge fun h ↦ ht (abs_le.mp h)
    exact le_mul_of_one_le_left (norm_nonneg _) h2

private theorem integral_eq_tentConv (x : ℝ) :
    ∫ t, gapKernel t * Complex.exp ((2 * π * t * x : ℝ) * Complex.I) = tentConv x := by
  have h := congrFun (continuous_tentConv.fourierInv_fourier_eq integrable_tentConv
    integrable_gapKernel) x
  rw [← h, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 3
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- The total mass of the kernel is `2 / 3`. -/
theorem integral_gapKernel : ∫ t, gapKernel t = 2 / 3 := by
  have h := integral_eq_tentConv 0
  simpa [tentConv_zero] using h

/-- **The Fourier transform of the kernel vanishes for `|x| ≥ 2`.** -/
theorem integral_gapKernel_mul_exp {x : ℝ} (hx : 2 ≤ |x|) :
    ∫ t, gapKernel t * Complex.exp ((2 * π * t * x : ℝ) * Complex.I) = 0 := by
  rw [integral_eq_tentConv, tentConv_eq_zero hx]

end ManyBody

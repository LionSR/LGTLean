/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntervalPacket
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Orthonormal time samples and the energy distribution modulo `w`

Let `U t = e^{-itH}` be a strongly continuous unitary group (`ManyBody.UnitaryFlow`) and let the
vector `x` have the energy distribution `μ`, a finite measure on `ℝ` with
`⟨x, U t x⟩ = ∫ e^{-ite} dμ(e)`. Let `w > 0`. The vectors `U (2π n / w) x`, `n ∈ ℤ`, are orthonormal
if and only if the image of `μ` in the circle `ℝ / wℤ` is the normalized Haar measure. Nothing is
assumed on the regularity or the support of `μ`. The proof uses that a finite measure on the circle
is determined by its Fourier coefficients.

## Main results

* `ManyBody.UnitaryFlow.circleMeasure_ext`: uniqueness of finite measures on the circle with given
  Fourier coefficients.
* `ManyBody.UnitaryFlow.map_circle_eq_iff`: two finite measures on `ℝ` have the same image in
  `ℝ / wℤ` if and only if their characteristic functions agree at the points `2π n / w`.
* `ManyBody.UnitaryFlow.orthonormal_samples_iff`: the criterion above.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {w : ℝ} [hw : Fact (0 < w)]

private def circleIntegral (μ : Measure (AddCircle w)) [IsFiniteMeasure μ] :
    C(AddCircle w, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

private theorem circleIntegral_apply (μ : Measure (AddCircle w)) [IsFiniteMeasure μ]
    (f : C(AddCircle w, ℂ)) : circleIntegral μ f = ∫ x, f x ∂μ := by
  rw [circleIntegral, ContinuousLinearMap.comp_apply, ← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ f)

/-- Two finite measures on the circle `ℝ / wℤ` with the same Fourier coefficients are equal. -/
theorem circleMeasure_ext {μ ν : Measure (AddCircle w)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℤ, ∫ x, AddCircle.fourier n x ∂μ = ∫ x, AddCircle.fourier n x ∂ν) : μ = ν := by
  have he : circleIntegral μ = circleIntegral ν := by
    refine ContinuousLinearMap.ext_on (s := Set.range (@AddCircle.fourier w)) ?_ ?_
    · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
        AddCircle.span_fourier_closure_eq_top, Submodule.top_coe]
    rintro _ ⟨n, rfl⟩
    rw [circleIntegral_apply, circleIntegral_apply, h n]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(AddCircle w, ℂ) := ⟨fun x ↦ f x, by fun_prop⟩
  have hg := congrArg (fun F : C(AddCircle w, ℂ) →L[ℂ] ℂ ↦ F g) he
  simpa only [circleIntegral_apply, g, ContinuousMap.coe_mk, integral_complex_ofReal,
    Complex.ofReal_inj] using hg

/-- Two finite measures on `ℝ` have the same image in `ℝ / wℤ` if and only if their characteristic
functions agree at the points `2π n / w`, `n ∈ ℤ`. -/
theorem map_circle_eq_iff {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.map (fun x : ℝ ↦ (x : AddCircle w)) = ν.map (fun x : ℝ ↦ (x : AddCircle w)) ↔
      ∀ n : ℤ, charFun μ (n * (2 * π / w)) = charFun ν (n * (2 * π / w)) := by
  have hi (ρ : Measure ℝ) (n : ℤ) :
      ∫ x, AddCircle.fourier n x ∂ρ.map (fun z : ℝ ↦ (z : AddCircle w)) =
        charFun ρ (n * (2 * π / w)) := by
    rw [integral_map AddCircle.measurable_mk'.aemeasurable
      (AddCircle.fourier n).continuous.aestronglyMeasurable, charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with x
    rw [AddCircle.fourier_coe_apply]
    push_cast
    congr 1
    ring
  constructor
  · intro hm n
    rw [← hi, ← hi, hm]
  intro ht
  apply circleMeasure_ext
  intro n
  rw [hi, hi, ht]

/-- The uniform distribution on an interval of length `w` is mapped to the normalized Haar measure
of `ℝ / wℤ`. -/
theorem map_intervalLaw (a : ℝ) :
    (intervalLaw a w).map (fun x : ℝ ↦ (x : AddCircle w)) = AddCircle.haarAddCircle := by
  rw [intervalLaw, Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable,
    (AddCircle.measurePreserving_mk w a).map_eq, AddCircle.volume_eq_smul_haarAddCircle,
    ← mul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw.out).ne'
      ENNReal.ofReal_ne_top, one_smul]

/-- **The vectors `U (2π n / w) x`, `n ∈ ℤ`, are orthonormal if and only if the energy distribution
of `x`, reduced modulo `w`, is the normalized Haar measure** of the circle `ℝ / wℤ`. -/
theorem orthonormal_samples_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {U : UnitaryFlow K} {x : K} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t)) :
    Orthonormal ℂ (fun n : ℤ ↦ U (n * (2 * π / w)) x) ↔
      μ.map (fun x : ℝ ↦ (x : AddCircle w)) = AddCircle.haarAddCircle := by
  have := intervalLaw_probability 0 hw.out
  rw [← map_intervalLaw (w := w) 0, map_circle_eq_iff, orthonormal_iff_ite]
  let τ := 2 * π / w
  have h (n m : ℤ) :
      ⟪U (n * τ) x, U (m * τ) x⟫_ℂ = charFun μ (((n - m : ℤ) : ℝ) * τ) := by
    rw [U.inner_apply_left, ← U.map_add, hμ, Int.cast_sub]
    congr 1
    ring
  have hi (n m : ℤ) :
      charFun (intervalLaw 0 w) (((n - m : ℤ) : ℝ) * τ) = if n = m then 1 else 0 := by
    rw [Int.cast_sub, sub_mul, ← inner_intervalWave]
    have ho := orthonormal_interval_samples (inner_intervalWave 0 w)
    have hh := orthonormal_iff_ite.mp ho (-n) (-m)
    simpa only [τ, Int.cast_neg, neg_neg, neg_inj] using hh
  constructor
  · intro hs n
    simpa only [sub_zero] using ((h n 0).symm.trans (hs n 0)).trans (hi n 0).symm
  intro ht n m
  rw [h, show τ = 2 * π / w from rfl, ht]
  exact hi n m

end ManyBody.UnitaryFlow

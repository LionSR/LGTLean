/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Evolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Time samples of a vector with a uniform energy distribution

Let `U t = e^{-itH}` be a strongly continuous unitary group on a complex inner product space and `x`
a vector whose energy distribution is the uniform distribution on an interval `(a, a + w]` of width
`w > 0`, `⟨x, U t x⟩ = w⁻¹ ∫_a^{a+w} e^{-ite} de` (`ManyBody.UnitaryFlow.IsIntervalPacket U x a w`).
Then the vectors `U (2π n / w) x`, `n ∈ ℤ`, are orthonormal.

The orbit of `x` is unitarily equivalent to the functions `e ↦ e^{-ite}` on the interval, considered
as functions on the circle `ℝ / wℤ` with the normalized Haar measure
(`ManyBody.UnitaryFlow.intervalWave a w t`). At the times `2π n / w` they are, up to sign
conventions, the Fourier basis of the circle. In particular, if the inner product space is complete,
it contains a copy of the whole space `L²` of the circle.

## Main definitions

* `ManyBody.UnitaryFlow.intervalLaw a w`: the uniform distribution on `(a, a + w]`.

## Main results

* `ManyBody.UnitaryFlow.IsIntervalPacket.orthonormal`: the samples are orthonormal.
* `ManyBody.UnitaryFlow.exists_interval_isometry`: an isometry from `L²` of the circle that maps
  `intervalWave a w t` to the vector at the time `t`, for all real `t`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

/-- The uniform distribution on the interval `(a, a + w]`, for `w > 0`: the density is `1 / w` with
respect to the Lebesgue measure. -/
def intervalLaw (a w : ℝ) : Measure ℝ :=
  (ENNReal.ofReal w)⁻¹ • volume.restrict (Ioc a (a + w))

theorem intervalLaw_absolutelyContinuous (a w : ℝ) : intervalLaw a w ≪ volume :=
  Measure.absolutelyContinuous_restrict.smul_left _

theorem intervalLaw_probability (a : ℝ) {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (intervalLaw a w) := by
  constructor
  rw [intervalLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    add_sub_cancel_left, smul_eq_mul, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

/-- The uniform distribution is also carried by `[a, a + w)`. -/
theorem ae_intervalLaw (a w : ℝ) : ∀ᵐ z ∂intervalLaw a w, z ∈ Ico a (a + w) := by
  have hm : intervalLaw a w ≪ volume.restrict (Ioc a (a + w)) :=
    Measure.AbsolutelyContinuous.rfl.smul_left _
  have hn : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ a + w := by simp [ae_iff]
  apply hm.ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae hn] with z hz hn
  exact ⟨hz.1.le, lt_of_le_of_ne hz.2 hn⟩

/-- The energy distribution of `x` is the uniform distribution on an interval with the left end
point `a` and the width `w > 0`. -/
structure IsIntervalPacket {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : UnitaryFlow K) (x : K) (a w : ℝ) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < w
  /-- `⟨x, U t x⟩ = ∫ e^{-ite} dμ(e)` with the uniform distribution `μ`. -/
  amplitude (t : ℝ) : ⟪x, U t x⟫_ℂ = charFun (intervalLaw a w) (-t)

section Phase

variable (a w : ℝ) [hw : Fact (0 < w)]

/-- The function `e ↦ e^{-ite}` for `a < e ≤ a + w`, as a function on the circle `ℝ / wℤ`. -/
def intervalPhase (t : ℝ) : AddCircle w → ℂ :=
  AddCircle.liftIoc w a fun e ↦ Complex.exp (-(t : ℂ) * e * Complex.I)

theorem memLp_intervalPhase (t : ℝ) :
    MemLp (intervalPhase a w t) 2 AddCircle.haarAddCircle := by
  refine MemLp.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
  · change AEStronglyMeasurable
      (fun z ↦ Complex.exp (-(t : ℂ) * (↑((AddCircle.measurableEquivIoc w a z).val) : ℂ) *
        Complex.I)) _
    have hm := (AddCircle.measurableEquivIoc w a).measurable
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · simp [intervalPhase, AddCircle.liftIoc, Complex.norm_exp]

/-- The function `e ↦ e^{-ite}`, `a < e ≤ a + w`, as an element of `L²` of the circle `ℝ / wℤ`. -/
def intervalWave (t : ℝ) : Lp ℂ 2 (@AddCircle.haarAddCircle w hw) :=
  (memLp_intervalPhase a w t).toLp _

theorem coe_intervalWave (t : ℝ) :
    intervalWave a w t =ᵐ[AddCircle.haarAddCircle] intervalPhase a w t :=
  (memLp_intervalPhase a w t).coeFn_toLp

end Phase

section Fourier

variable (a w : ℝ) [hw : Fact (0 < w)]

/-- `⟨intervalWave s, intervalWave t⟩ = ∫ e^{i (s - t) e} dμ(e)` with the uniform distribution `μ`
on `(a, a + w]`. -/
theorem inner_intervalWave (s t : ℝ) :
    ⟪intervalWave a w s, intervalWave a w t⟫_ℂ = charFun (intervalLaw a w) (s - t) := by
  rw [L2.inner_def]
  trans ∫ z, ⟪intervalPhase a w s z, intervalPhase a w t z⟫_ℂ ∂AddCircle.haarAddCircle
  · apply integral_congr_ae
    filter_upwards [coe_intervalWave a w s, coe_intervalWave a w t] with z hs ht
    rw [hs, ht]
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage w a,
    charFun_apply_real, intervalLaw, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hw.out.le]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro e he
  simp only [intervalPhase, AddCircle.liftIoc_coe_apply he, RCLike.inner_apply,
    ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

/-- At the time `-2π n / w` the function `intervalWave` is the `n`-th element of the Fourier basis
of the circle. -/
theorem intervalWave_sample (n : ℤ) :
    intervalWave a w (-n * (2 * π / w)) = AddCircle.fourierBasis n := by
  apply Lp.ext
  rw [AddCircle.coe_fourierBasis]
  filter_upwards [coe_intervalWave a w (-n * (2 * π / w)),
    AddCircle.coeFn_fourierLp 2 n] with z hz hn
  rw [hz, hn]
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, e ∈ Ioc a (a + w) ∧ ↑e = z :=
    ⟨AddCircle.equivIoc w a z, (AddCircle.equivIoc w a z).property, AddCircle.coe_equivIoc⟩
  rw [intervalPhase, AddCircle.liftIoc_coe_apply he, AddCircle.fourier_coe_apply]
  push_cast
  congr 1
  ring

end Fourier

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : UnitaryFlow K} {x : K} {a w : ℝ}

/-- `⟨U s x, U t x⟩ = ∫ e^{i (s - t) e} dμ(e)` with the uniform distribution `μ` on the interval. -/
theorem IsIntervalPacket.inner (hx : U.IsIntervalPacket x a w) (s t : ℝ) :
    ⟪U s x, U t x⟫_ℂ = charFun (intervalLaw a w) (s - t) := by
  rw [U.inner_apply_left, ← U.map_add, hx.amplitude]
  congr 1
  ring

/-- Let `⟨y s, y t⟩ = ∫ e^{i (s - t) e} dμ(e)` with the uniform distribution `μ` on an interval of
width `w`. Then the vectors `y (-2π n / w)`, `n ∈ ℤ`, are orthonormal. -/
theorem orthonormal_interval_samples {y : ℝ → K} [Fact (0 < w)]
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun (intervalLaw a w) (s - t)) :
    Orthonormal ℂ (fun n : ℤ ↦ y (-n * (2 * π / w))) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [hy, ← inner_intervalWave, intervalWave_sample, intervalWave_sample]
  exact orthonormal_iff_ite.mp AddCircle.fourierBasis.orthonormal _ _

/-- **The vectors `U (2π n / w) x`, `n ∈ ℤ`, are orthonormal**, if the energy distribution of `x` is
uniform on an interval of width `w`. -/
theorem IsIntervalPacket.orthonormal (hx : U.IsIntervalPacket x a w) :
    Orthonormal ℂ (fun n : ℤ ↦ U (n * (2 * π / w)) x) := by
  have : Fact (0 < w) := ⟨hx.width_pos⟩
  simpa only [Function.comp_def, Int.cast_neg, neg_neg] using
    (orthonormal_interval_samples (y := fun t ↦ U t x) hx.inner).comp Neg.neg neg_injective

/-- Let `V` be an isometry from `L²` of the circle and `v` a function in this space. A vector `z`
with the norm of `v` and the same inner products with the images of the Fourier basis is equal to
`V v`. -/
theorem interval_isometry_eq [CompleteSpace K] [hw : Fact (0 < w)]
    (V : Lp ℂ 2 (@AddCircle.haarAddCircle w hw) →ₗᵢ[ℂ] K)
    {v : Lp ℂ 2 (@AddCircle.haarAddCircle w hw)} {z : K}
    (h : ∀ n : ℤ, ⟪V (intervalWave a w (-n * (2 * π / w))), z⟫_ℂ =
      ⟪intervalWave a w (-n * (2 * π / w)), v⟫_ℂ)
    (hz : ⟪z, z⟫_ℂ = ⟪v, v⟫_ℂ) : V v = z := by
  let b := @AddCircle.fourierBasis w hw
  have hA : V.toContinuousLinearMap.adjoint z = v := by
    apply b.repr.injective
    ext n
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪V (b n), z⟫_ℂ = _
    simpa only [intervalWave_sample, b] using h n
  have ht : ⟪V v, z⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← hA]
    exact (V.toContinuousLinearMap.adjoint_inner_right _ _).symm
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
    V.inner_map_map, ← inner_conj_symm z, ht, inner_conj_symm, hz]
  abel

/-- Let `⟨y s, y t⟩ = ∫ e^{i (s - t) e} dμ(e)` in a complex Hilbert space, with the uniform
distribution `μ` on an interval of width `w`. There is a linear isometry from `L²` of the circle
`ℝ / wℤ` into the Hilbert space that maps `intervalWave a w t` to `y t` for every real `t`. -/
theorem exists_interval_isometry [CompleteSpace K] [hw : Fact (0 < w)] {y : ℝ → K}
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun (intervalLaw a w) (s - t)) :
    ∃ V : Lp ℂ 2 (@AddCircle.haarAddCircle w hw) →ₗᵢ[ℂ] K,
      ∀ t, V (intervalWave a w t) = y t := by
  let b := @AddCircle.fourierBasis w hw
  have h := orthonormal_interval_samples hy
  let V := h.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  have hb (n : ℤ) : V (b n) = y (-n * (2 * π / w)) := by
    change h.orthogonalFamily.linearIsometry (b.repr (b n)) = _
    rw [b.repr_self, OrthogonalFamily.linearIsometry_apply_single,
      LinearIsometry.toSpanSingleton_apply, one_smul]
  refine ⟨V, fun t ↦ ?_⟩
  apply interval_isometry_eq V (a := a)
  · intro s
    rw [intervalWave_sample, hb, hy, ← inner_intervalWave, intervalWave_sample]
  rw [hy, inner_intervalWave]

end ManyBody.UnitaryFlow

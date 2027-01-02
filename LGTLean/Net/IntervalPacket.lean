/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Evolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Sampling a packet with uniform energy on an interval

For an interval of width `w` the time step `2π / w` gives an orthonormal
sequence of translates. Use the circle of circumference `w` to compare
all inner products along the orbit, including at nonintegral times.
The flow acts on the original Hilbert space.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

/-- Uniform energy in an interval with left endpoint `a` and positive width `w`. -/
def intervalLaw (a w : ℝ) : Measure ℝ :=
  (ENNReal.ofReal w)⁻¹ • volume.restrict (Ioc a (a + w))

theorem intervalLaw_absolutelyContinuous (a w : ℝ) : intervalLaw a w ≪ volume :=
  Measure.absolutelyContinuous_restrict.smul_left _

theorem intervalLaw_probability (a : ℝ) {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (intervalLaw a w) := by
  constructor
  rw [intervalLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    add_sub_cancel_left, smul_eq_mul, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

theorem ae_intervalLaw (a w : ℝ) : ∀ᵐ z ∂intervalLaw a w, z ∈ Ico a (a + w) := by
  have hm : intervalLaw a w ≪ volume.restrict (Ioc a (a + w)) :=
    Measure.AbsolutelyContinuous.rfl.smul_left _
  have hn : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ a + w := by simp [ae_iff]
  apply hm.ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae hn] with z hz hn
  exact ⟨hz.1.le, lt_of_le_of_ne hz.2 hn⟩

/-- A packet specified by its survival amplitude, with uniform law on an interval. -/
structure IsIntervalPacket {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : UnitaryFlow K) (x : K) (a w : ℝ) : Prop where
  width_pos : 0 < w
  amplitude (t : ℝ) : ⟪x, U t x⟫_ℂ = charFun (intervalLaw a w) (-t)

section Phase

variable (a w : ℝ) [hw : Fact (0 < w)]

/-- The phase at time `t` in the energy representation on the circle. -/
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

/-- A unit vector of phases indexed by energies modulo the width. -/
def intervalWave (t : ℝ) : Lp ℂ 2 (@AddCircle.haarAddCircle w hw) :=
  (memLp_intervalPhase a w t).toLp _

theorem coe_intervalWave (t : ℝ) :
    intervalWave a w t =ᵐ[AddCircle.haarAddCircle] intervalPhase a w t :=
  (memLp_intervalPhase a w t).coeFn_toLp

end Phase

section Fourier

variable (a w : ℝ) [hw : Fact (0 < w)]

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

theorem IsIntervalPacket.inner (hx : U.IsIntervalPacket x a w) (s t : ℝ) :
    ⟪U s x, U t x⟫_ℂ = charFun (intervalLaw a w) (s - t) := by
  rw [U.inner_apply_left, ← U.map_add, hx.amplitude]
  congr 1
  ring

theorem orthonormal_interval_samples {y : ℝ → K} [Fact (0 < w)]
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun (intervalLaw a w) (s - t)) :
    Orthonormal ℂ (fun n : ℤ ↦ y (-n * (2 * π / w))) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [hy, ← inner_intervalWave, intervalWave_sample, intervalWave_sample]
  exact orthonormal_iff_ite.mp AddCircle.fourierBasis.orthonormal _ _

/-- All samples one period `2π / w` apart are mutually orthogonal and have norm one. -/
theorem IsIntervalPacket.orthonormal (hx : U.IsIntervalPacket x a w) :
    Orthonormal ℂ (fun n : ℤ ↦ U (n * (2 * π / w)) x) := by
  have : Fact (0 < w) := ⟨hx.width_pos⟩
  simpa only [Function.comp_def, Int.cast_neg, neg_neg] using
    (orthonormal_interval_samples (y := fun t ↦ U t x) hx.inner).comp Neg.neg neg_injective

/-- To identify a vector in the image it suffices to check its norm and
its inner products against the Fourier samples. -/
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

/-- The uniform energy law forces a full copy of the space of square integrable
functions on the interval. Under this isometry a phase at any real time is the
corresponding vector of the family. -/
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

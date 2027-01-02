/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SamplingLaw

/-!
# The energy distribution of a vector with orthonormal time samples

Let `U t = e^{-itH}` be a strongly continuous unitary group and `x` a vector with the energy
distribution `μ`, `⟨x, U t x⟩ = ∫ e^{-ite} dμ(e)`. Let `w > 0` and let the vectors `U (2π n / w) x`,
`n ∈ ℤ`, be orthonormal. Then `μ(A) ≤ |A| / w` for every set `A`, where `|A|` is the Lebesgue
measure. So a set that carries `μ` has at least the measure `w`, whether or not it is an interval;
in the case of equality `μ` is the uniform distribution on this set. In terms of the time step
`τ = 2π / w`: a vector whose translates by `τ` are orthonormal, with an energy distribution carried
by a set `A` of finite measure, satisfies `τ |A| ≥ 2π`.

By `LGTLean/Net/SamplingLaw.lean` the reduction of `μ` modulo `w` is the Haar measure of the circle,
which gives the bound on every interval of length `w`.

## Main results

* `ManyBody.UnitaryFlow.law_le_of_orthonormal_samples`: `μ ≤ w⁻¹ · (Lebesgue measure)`.
* `ManyBody.UnitaryFlow.law_eq_of_orthonormal_samples`: the case of equality.
* `ManyBody.UnitaryFlow.isIntervalPacket_iff_orthonormal_samples`: for an energy distribution on
  `[a, a + w]`, the samples are orthonormal if and only if it is uniform.
* `ManyBody.UnitaryFlow.time_mul_volume_of_orthonormal_samples`: `τ |A| ≥ 2π`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {w : ℝ} {μ : Measure ℝ}

section Circle

variable [hw : Fact (0 < w)]

private theorem univ_of_map_circle
    (h : μ.map (fun x : ℝ ↦ (x : AddCircle w)) = AddCircle.haarAddCircle) :
    μ univ = 1 := by
  simpa only [Measure.map_apply AddCircle.measurable_mk' MeasurableSet.univ,
    preimage_univ, measure_univ] using congrArg (fun ν : Measure (AddCircle w) ↦ ν univ) h

private theorem restrict_le_intervalLaw
    (h : μ.map (fun x : ℝ ↦ (x : AddCircle w)) = AddCircle.haarAddCircle) (a : ℝ) :
    μ.restrict (Ioc a (a + w)) ≤ intervalLaw a w := by
  let q := fun x : ℝ ↦ (x : AddCircle w)
  let r := fun t : AddCircle w ↦ ((AddCircle.equivIoc w a t : Ioc a (a + w)) : ℝ)
  have hq : Measurable q := AddCircle.measurable_mk'
  have hr : Measurable r := measurable_subtypeVal.comp (AddCircle.measurableEquivIoc w a).measurable
  have he (ν : Measure ℝ) (hν : ∀ᵐ x ∂ν, x ∈ Ioc a (a + w)) :
      (ν.map q).map r = ν := by
    rw [Measure.map_map hr hq]
    refine Eq.trans ?_ (Measure.map_id (μ := ν))
    apply Measure.map_congr
    filter_upwards [hν] with x hx
    simp only [Function.comp_apply, r, q, AddCircle.equivIoc_coe_eq hx, id]
  have hi : ∀ᵐ x ∂intervalLaw a w, x ∈ Ioc a (a + w) := by
    unfold intervalLaw
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  have hm := Measure.map_mono (Measure.restrict_le_self (μ := μ) (s := Ioc a (a + w))) hq
  rw [show μ.map q = (intervalLaw a w).map q from h.trans (map_intervalLaw a).symm] at hm
  simpa only [he _ (ae_restrict_mem measurableSet_Ioc), he _ hi] using Measure.map_mono hm hr

/-- If the image of `μ` in the circle `ℝ / wℤ` is the normalized Haar measure, then
`μ ≤ w⁻¹ · (Lebesgue measure)`. -/
theorem le_volume_of_map_circle
    (h : μ.map (fun x : ℝ ↦ (x : AddCircle w)) = AddCircle.haarAddCircle) :
    μ ≤ (ENNReal.ofReal w)⁻¹ • volume := by
  have hd := pairwise_disjoint_Ioc_zsmul w
  have he (ν : Measure ℝ) :
      ν = Measure.sum (fun n : ℤ ↦ ν.restrict (Ioc (n • w) ((n + 1) • w))) := by
    rw [← Measure.restrict_iUnion hd (fun _ ↦ measurableSet_Ioc),
      iUnion_Ioc_zsmul hw.out, Measure.restrict_univ]
  rw [he μ, he ((ENNReal.ofReal w)⁻¹ • volume)]
  apply Measure.le_iff'.mpr
  intro s
  rw [Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [add_smul, one_smul, Measure.restrict_smul]
  exact Measure.le_iff'.mp (restrict_le_intervalLaw h (n • w)) s

end Circle

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : UnitaryFlow K} {x : K} [IsFiniteMeasure μ]

/-- If the samples `U (2π n / w) x` are orthonormal, the energy distribution of `x` is at most `w⁻¹`
times the Lebesgue measure. -/
theorem law_le_of_orthonormal_samples (hw : 0 < w)
    (hμ : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t))
    (h : Orthonormal ℂ (fun n : ℤ ↦ U (n * (2 * π / w)) x)) :
    μ ≤ (ENNReal.ofReal w)⁻¹ • volume := by
  have : Fact (0 < w) := ⟨hw⟩
  exact le_volume_of_map_circle ((orthonormal_samples_iff hμ).mp h)

/-- If the samples `U (2π n / w) x` are orthonormal, `w μ(s) ≤ |s|` for every set `s` of
energies. -/
theorem volume_bound_of_orthonormal_samples (hw : 0 < w)
    (hμ : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t))
    (h : Orthonormal ℂ (fun n : ℤ ↦ U (n * (2 * π / w)) x)) (s : Set ℝ) :
    ENNReal.ofReal w * μ s ≤ volume s := by
  have hl := Measure.le_iff'.mp (law_le_of_orthonormal_samples hw hμ h) s
  rw [_root_.smul_apply, smul_eq_mul] at hl
  apply (mul_le_mul_right hl (ENNReal.ofReal w)).trans
  rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hw).ne'
    ENNReal.ofReal_ne_top, one_mul]

/-- If the samples `U (2π n / w) x` are orthonormal and the energy distribution is carried by a set
`s` with the Lebesgue measure `w`, then it is the uniform distribution on `s`. -/
theorem law_eq_of_orthonormal_samples (hw : 0 < w)
    (hμ : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t))
    (h : Orthonormal ℂ (fun n : ℤ ↦ U (n * (2 * π / w)) x))
    {s : Set ℝ} (hs : ∀ᵐ z ∂μ, z ∈ s) (hv : volume s = ENNReal.ofReal w) :
    μ = (ENNReal.ofReal w)⁻¹ • volume.restrict s := by
  have : Fact (0 < w) := ⟨hw⟩
  have hm := (orthonormal_samples_iff hμ).mp h
  have hu := univ_of_map_circle hm
  have hl := Measure.restrict_mono (Subset.refl s) (le_volume_of_map_circle hm)
  rw [Measure.restrict_eq_self_of_ae_mem hs, Measure.restrict_smul] at hl
  apply Measure.eq_of_le_of_measure_univ_eq hl
  rw [hu, _root_.smul_apply, Measure.restrict_apply_univ, hv, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top]

/-- Let the energy distribution of `x` be carried by the closed interval `[a, a + w]`. It is the
uniform distribution if and only if the samples `U (2π n / w) x` are orthonormal. In particular the
end points then have the mass zero. -/
theorem isIntervalPacket_iff_orthonormal_samples {a : ℝ} (hw : 0 < w)
    (hμ : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t))
    (hs : ∀ᵐ z ∂μ, z ∈ Icc a (a + w)) :
    U.IsIntervalPacket x a w ↔ Orthonormal ℂ (fun n : ℤ ↦ U (n * (2 * π / w)) x) := by
  refine ⟨fun h ↦ h.orthonormal, fun h ↦ ⟨hw, ?_⟩⟩
  have he : μ = intervalLaw a w := by
    rw [intervalLaw, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact law_eq_of_orthonormal_samples hw hμ h hs (by rw [Real.volume_Icc, add_sub_cancel_left])
  exact he ▸ hμ

/-- **A speed limit for a sequence of orthonormal states.** If the vectors `U (n τ) x`, `n ∈ ℤ`, are
orthonormal and the energy distribution of `x` is carried by a set `s` of finite Lebesgue measure,
then `τ |s| ≥ 2π`. -/
theorem time_mul_volume_of_orthonormal_samples {τ : ℝ} (hτ : 0 < τ)
    (hμ : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t))
    (h : Orthonormal ℂ (fun n : ℤ ↦ U (n * τ) x))
    {s : Set ℝ} (hs : ∀ᵐ z ∂μ, z ∈ s) (hv : volume s ≠ ∞) :
    2 * π ≤ τ * (volume : Measure ℝ).real s := by
  let p := 2 * π / τ
  have hp : 0 < p := by unfold p; positivity
  have ht : 2 * π / p = τ := div_div_cancel₀ (by positivity)
  have ho : Orthonormal ℂ (fun n : ℤ ↦ U (n * (2 * π / p)) x) := ht.symm ▸ h
  have : Fact (0 < p) := ⟨hp⟩
  have hm := (orthonormal_samples_iff hμ).mp ho
  have hu : μ s = 1 := by
    rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hs]
    exact univ_of_map_circle hm
  have hl := volume_bound_of_orthonormal_samples hp hμ ho s
  rw [hu, mul_one] at hl
  rw [mul_comm τ, ← div_le_iff₀ hτ]
  change p ≤ (volume s).toReal
  simpa only [ENNReal.toReal_ofReal hp.le] using ENNReal.toReal_mono hv hl

end ManyBody.UnitaryFlow

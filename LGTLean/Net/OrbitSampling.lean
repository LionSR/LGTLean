/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EnergySamples
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Approximating a time orbit by equally spaced samples

Let `μ` be a finite measure on `ℝ` carried by an interval `[a, a + w)`, and let `y : ℝ → K` be a
curve in a complex Hilbert space with `⟨y s, y t⟩ = ∫ e^{i (s - t) e} dμ(e)`, the characteristic
function of `μ` at `s - t`. An example is the orbit `y t = e^{-itH} x` of a vector whose energy
distribution is `μ`. Put `h = 2π / w`. For every `ε > 0` there is an integer `B ≥ 0` such that for
all `T ≥ 0` and all `t ∈ [0, T]`

`dist (y t, span {y (i h) : -B ≤ i ≤ ⌊T / h⌋ + B}) < ε`.

The number `B` of additional samples at either end depends on `μ` and `ε`, but not on `T`. Hence the
orbit up to the time `T` is within `ε` of a space of dimension at most `T w / (2π) + C`.

On one period `0 ≤ t ≤ h` finitely many samples suffice by compactness, since the span of all
samples is dense in the span of the orbit. This approximation is then translated by multiples of
`h`.

## Main results

* `ManyBody.UnitaryFlow.finite_samples_of_ae_interval`: the approximation by samples.
* `ManyBody.UnitaryFlow.exists_span_of_ae_interval`: the bound on the dimension.
* `ManyBody.UnitaryFlow.finite_interval_samples`, `ManyBody.UnitaryFlow.exists_interval_span`: the
  case of the uniform distribution on the interval (`ManyBody.UnitaryFlow.intervalLaw`).
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {a w : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- A curve whose inner products are `⟨y s, y t⟩ = ∫ e^{i (s - t) e} dμ(e)` for a finite measure `μ`
is continuous in norm. -/
theorem continuous_of_energyLaw {y : ℝ → K}
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun μ (s - t)) : Continuous y := by
  have h (s t : ℝ) : ‖y s - y t‖ ^ 2 = 2 * μ.real univ - 2 * (charFun μ (s - t)).re := by
    have hu (u : ℝ) : ‖y u‖ ^ 2 = μ.real univ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hy, sub_self, charFun_zero]
      rfl
    rw [norm_sub_sq (𝕜 := ℂ), hu, hu, hy, RCLike.re_to_complex]
    ring
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto _ _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun s ↦ ‖y s - y t‖ ^ 2) := by
    simp_rw [h]
    have he := continuous_charFun (μ := μ)
    fun_prop
  simpa [Real.sqrt_sq (norm_nonneg _)] using hc.sqrt.continuousAt (x := t) |>.tendsto

/-- The curve `t ↦ intervalWave a w t` of phases on the circle is continuous in `L²`. -/
theorem continuous_intervalWave (a w : ℝ) [hw : Fact (0 < w)] :
    Continuous (intervalWave a w) := by
  have := intervalLaw_probability a hw.out
  exact continuous_of_energyLaw (inner_intervalWave a w)

private theorem finite_interval_approximation (hw : 0 < w)
    (hμ : ∀ᵐ e ∂μ, e ∈ Ico a (a + w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℤ, ∀ t ∈ Icc 0 (2 * π / w), ∃ (s : Finset ℤ) (c : ℤ → ℂ),
      (∀ i ∈ s, |i| ≤ B) ∧
        ‖energyWave μ t - ∑ i ∈ s, c i • energyWave μ (i * (2 * π / w))‖ < ε := by
  classical
  let b (i : ℤ) := energyWave μ (i * (2 * π / w))
  let A (s : Finset ℤ) := {t : ℝ | ∃ c : ℤ → ℂ,
    ‖energyWave μ t - ∑ i ∈ s, c i • b i‖ < ε}
  have ho (s) : IsOpen (A s) := by
    rw [show A s = ⋃ c : ℤ → ℂ, {t : ℝ |
        ‖energyWave μ t - ∑ i ∈ s, c i • b i‖ < ε} from by ext; simp [A]]
    exact isOpen_iUnion fun _ ↦ isOpen_lt ((continuous_of_energyLaw (inner_energyWave μ)).sub
      continuous_const).norm continuous_const
  have hc : Icc 0 (2 * π / w) ⊆ ⋃ s, A s := by
    intro t _
    obtain ⟨z, hz, he⟩ := Metric.mem_closure_iff.mp
      (energyWave_mem_sample_closure hw hμ t) ε hε
    change z ∈ Submodule.span ℂ (range b) at hz
    rw [← Finsupp.range_linearCombination] at hz
    obtain ⟨c, rfl⟩ := hz
    exact mem_iUnion.mpr ⟨c.support, c, by
      simpa only [dist_eq_norm, Finsupp.linearCombination_apply, Finsupp.sum] using he⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover A ho hc
  obtain ⟨B, hB⟩ := ((F.biUnion id).image (fun n ↦ |n|)).bddAbove
  refine ⟨B, fun t ht ↦ ?_⟩
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hF ht)
  obtain ⟨hsF, c, hc⟩ := mem_iUnion.mp hs
  exact ⟨s, c, fun i hi ↦ hB (Finset.mem_image_of_mem _
    (Finset.mem_biUnion.mpr ⟨s, hsF, hi⟩)), hc⟩

/-- Let `μ` be carried by `[a, a + w)` and `⟨y s, y t⟩ = ∫ e^{i (s - t) e} dμ(e)`. For every `ε > 0`
there is `B ≥ 0`, independent of `T`, such that for `0 ≤ t ≤ T` the vector `y t` is within `ε` of
the span of the samples `y (i h)`, `-B ≤ i ≤ ⌊T / h⌋ + B`, where `h = 2π / w`. -/
theorem finite_samples_of_ae_interval [CompleteSpace K] {y : ℝ → K} (hw : 0 < w)
    (hμ : ∀ᵐ e ∂μ, e ∈ Ico a (a + w))
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun μ (s - t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ T : ℝ, 0 ≤ T →
      let h := 2 * π / w
      let S := Submodule.span ℂ ((fun i : ℤ ↦ y (i * h)) '' Icc (-B) (⌊T / h⌋ + B))
      ∀ t ∈ Icc 0 T, ∃ z ∈ S, ‖y t - z‖ < ε := by
  obtain ⟨b, hb⟩ := finite_interval_approximation hw hμ hε
  refine ⟨max b 0, le_max_right _ _, ?_⟩
  intro T _ h S t ht
  have hp : 0 < h := by unfold h; positivity
  let k := ⌊t / h⌋
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (div_nonneg ht.1 hp.le)
  have hk' : k ≤ ⌊T / h⌋ := Int.floor_mono (div_le_div_of_nonneg_right ht.2 hp.le)
  let r := t - k * h
  have hr : r ∈ Icc 0 h := by
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le _)), ?_⟩
    have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / h))
    unfold r k
    linarith
  obtain ⟨s, c, hs, he⟩ := hb r hr
  obtain ⟨V, hV, hVy⟩ := exists_orbit_contraction (le_refl μ) (inner_energyWave μ)
    (v := fun u ↦ y (u + k * h)) (fun s t ↦ by rw [hy, add_sub_add_right_eq_sub])
  let z := ∑ i ∈ s, c i • energyWave μ (i * (2 * π / w))
  refine ⟨V z, ?_, ?_⟩
  · unfold z
    rw [map_sum]
    refine S.sum_mem fun i hi ↦ ?_
    rw [map_smul, hVy]
    refine S.smul_mem _ (Submodule.subset_span ⟨k + i, ?_, ?_⟩)
    · have hsi := abs_le.mp (hs i hi)
      constructor <;> omega
    · push_cast
      congr 1
      unfold h
      ring
  · have hb' : ‖V (energyWave μ r - z)‖ < ε :=
      (V.le_opNorm _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hV).trans_lt he)
    rw [map_sub, hVy, show r + k * h = t by unfold r; ring] at hb'
    exact hb'

/-- Under the same hypotheses, for every `ε > 0` there is a constant `C` such that for every `T ≥ 0`
a single subspace of dimension at most `T w / (2π) + C` contains a vector at a distance less than
`ε` from `y t`, for every `t ∈ [0, T]`. -/
theorem exists_span_of_ae_interval [CompleteSpace K] {y : ℝ → K} (hw : 0 < w)
    (hμ : ∀ᵐ e ∂μ, e ∈ Ico a (a + w))
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun μ (s - t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T → ∃ S : Submodule ℂ K,
      FiniteDimensional ℂ S ∧ (Module.finrank ℂ S : ℝ) ≤ T * (w / (2 * π)) + C ∧
        ∀ t ∈ Icc 0 T, ∃ z ∈ S, ‖y t - z‖ < ε := by
  classical
  obtain ⟨B, hB, h⟩ := finite_samples_of_ae_interval hw hμ hy hε
  refine ⟨2 * B + 1, fun T hT ↦ ?_⟩
  let d := 2 * π / w
  have hd : 0 < d := by unfold d; positivity
  let s := (Finset.Icc (-B) (⌊T / d⌋ + B)).image (fun i : ℤ ↦ y (i * d))
  refine ⟨Submodule.span ℂ (s : Set K), inferInstance, ?_, ?_⟩
  · have hdim : Module.finrank ℂ (Submodule.span ℂ (s : Set K)) ≤
        (Finset.Icc (-B) (⌊T / d⌋ + B)).card :=
      (finrank_span_finset_le_card s).trans Finset.card_image_le
    rw [Int.card_Icc] at hdim
    have h₀ : 0 ≤ ⌊T / d⌋ := Int.floor_nonneg.mpr (div_nonneg hT hd.le)
    have h₁ : 0 ≤ ⌊T / d⌋ + B + 1 - -B := by omega
    apply (Nat.cast_le (α := ℝ) |>.mpr hdim).trans
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h₁]
    push_cast
    have h₂ : T * (w / (2 * π)) = T / d := by unfold d; rw [div_div_eq_mul_div, mul_div_assoc]
    rw [h₂]
    linarith [Int.floor_le (T / d)]
  · simpa only [s, Finset.coe_image, Finset.coe_Icc, d] using h T hT

/-- The approximation `ManyBody.UnitaryFlow.finite_samples_of_ae_interval` for the uniform
distribution of the energy on an interval of width `w`. -/
theorem finite_interval_samples [CompleteSpace K] {y : ℝ → K} (hw : 0 < w)
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun (intervalLaw a w) (s - t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ T : ℝ, 0 ≤ T →
      let h := 2 * π / w
      let S := Submodule.span ℂ ((fun i : ℤ ↦ y (i * h)) '' Icc (-B) (⌊T / h⌋ + B))
      ∀ t ∈ Icc 0 T, ∃ z ∈ S, ‖y t - z‖ < ε := by
  have := intervalLaw_probability a hw
  exact finite_samples_of_ae_interval hw (ae_intervalLaw a w) hy hε

/-- The bound `T w / (2π) + C` of `ManyBody.UnitaryFlow.exists_span_of_ae_interval` for the uniform
distribution of the energy on an interval of width `w`. -/
theorem exists_interval_span [CompleteSpace K] {y : ℝ → K} (hw : 0 < w)
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun (intervalLaw a w) (s - t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T → ∃ S : Submodule ℂ K,
      FiniteDimensional ℂ S ∧ (Module.finrank ℂ S : ℝ) ≤ T * (w / (2 * π)) + C ∧
        ∀ t ∈ Icc 0 T, ∃ z ∈ S, ‖y t - z‖ < ε := by
  have := intervalLaw_probability a hw
  exact exists_span_of_ae_interval hw (ae_intervalLaw a w) hy hε

end ManyBody.UnitaryFlow

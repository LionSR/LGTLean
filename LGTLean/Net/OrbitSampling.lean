/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntervalPacket
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Approximation by a finite interval of samples

All times in `[0,T]` can be handled by the orthogonal samples there
with a bounded number of extra grid points at either end. The number
of extra points can depend on the accuracy. First approximate phases
on one compact period, then translate that approximation to each period.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

section Phase

variable (a w : ℝ) [hw : Fact (0 < w)]

theorem continuous_intervalWave : Continuous (intervalWave a w) := by
  have := intervalLaw_probability a hw.out
  have h (s t : ℝ) :
      ‖intervalWave a w s - intervalWave a w t‖ ^ 2 =
        2 - 2 * (charFun (intervalLaw a w) (s - t)).re := by
    have hu (u : ℝ) : ‖intervalWave a w u‖ ^ 2 = 1 := by
      have hh := congrArg Complex.re (inner_intervalWave a w u u)
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re, sub_self, charFun_zero] at hh
      exact hh.trans (by simp)
    rw [norm_sub_sq (𝕜 := ℂ), hu, hu, inner_intervalWave, RCLike.re_to_complex]
    ring
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto _ _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun s ↦ ‖intervalWave a w s - intervalWave a w t‖ ^ 2) := by
    simp_rw [h]
    have he := continuous_charFun (μ := intervalLaw a w)
    fun_prop
  simpa [Real.sqrt_sq (norm_nonneg _)] using hc.sqrt.continuousAt (x := t) |>.tendsto

private theorem finite_interval_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℤ, ∀ t ∈ Icc 0 (2 * π / w), ∃ (s : Finset ℤ) (c : ℤ → ℂ),
      (∀ i ∈ s, |i| ≤ B) ∧
        ‖intervalWave a w t - ∑ i ∈ s, c i • AddCircle.fourierBasis i‖ < ε := by
  classical
  let b := @AddCircle.fourierBasis w hw
  let A (s : Finset ℤ) := {t : ℝ | ∃ c : ℤ → ℂ,
    ‖intervalWave a w t - ∑ i ∈ s, c i • b i‖ < ε}
  have ho (s) : IsOpen (A s) := by
    rw [show A s = ⋃ c : ℤ → ℂ, {t : ℝ |
        ‖intervalWave a w t - ∑ i ∈ s, c i • b i‖ < ε} from by ext; simp [A]]
    exact isOpen_iUnion fun _ ↦ isOpen_lt ((continuous_intervalWave a w).sub
      continuous_const).norm continuous_const
  have hc : Icc 0 (2 * π / w) ⊆ ⋃ s, A s := by
    intro t _
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp (b.hasSum_repr (intervalWave a w t)) ε hε).exists
    exact mem_iUnion.mpr ⟨s, b.repr (intervalWave a w t), by
      rwa [← dist_eq_norm, dist_comm]⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover A ho hc
  obtain ⟨B, hB⟩ := ((F.biUnion id).image (fun n ↦ |n|)).bddAbove
  refine ⟨B, fun t ht ↦ ?_⟩
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hF ht)
  obtain ⟨hsF, c, hc⟩ := mem_iUnion.mp hs
  exact ⟨s, c, fun i hi ↦ hB (Finset.mem_image_of_mem _
    (Finset.mem_biUnion.mpr ⟨s, hsF, hi⟩)), hc⟩

end Phase

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : UnitaryFlow K} {x : K} {a w : ℝ}

/-- For every positive error there is a fixed buffer of extra samples at each
end of the observation interval. No dependence on `T` is hidden in this buffer. -/
theorem finite_interval_samples [CompleteSpace K] {y : ℝ → K} (hw : 0 < w)
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun (intervalLaw a w) (s - t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ T : ℝ, 0 ≤ T →
      let h := 2 * π / w
      let S := Submodule.span ℂ ((fun i : ℤ ↦ y (i * h)) '' Icc (-B) (⌊T / h⌋ + B))
      ∀ t ∈ Icc 0 T, ∃ z ∈ S, ‖y t - z‖ < ε := by
  have : Fact (0 < w) := ⟨hw⟩
  obtain ⟨b, hb⟩ := finite_interval_approximation a w hε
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
  obtain ⟨V, hV⟩ := exists_interval_isometry (a := a) (w := w)
    (y := fun u ↦ y (u + k * h)) (fun s t ↦ by rw [hy, add_sub_add_right_eq_sub])
  refine ⟨V (∑ i ∈ s, c i • AddCircle.fourierBasis i), ?_, ?_⟩
  · rw [map_sum]
    refine S.sum_mem fun i hi ↦ ?_
    rw [map_smul, ← intervalWave_sample a, hV]
    refine S.smul_mem _ (Submodule.subset_span ⟨k - i, ?_, ?_⟩)
    · have hsi := abs_le.mp (hs i hi)
      constructor <;> omega
    · push_cast
      congr 1
      unfold h
      ring
  · rw [← V.norm_map (intervalWave a w r - _), map_sub, hV,
      show r + k * h = t by unfold r; ring] at he
    exact he

/-- The leading dimension in the finite approximation is width over `2π`
per unit of time. This upper estimate holds for every fixed positive accuracy. -/
theorem exists_interval_span [CompleteSpace K] {y : ℝ → K} (hw : 0 < w)
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = charFun (intervalLaw a w) (s - t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T → ∃ S : Submodule ℂ K,
      FiniteDimensional ℂ S ∧ (Module.finrank ℂ S : ℝ) ≤ T * (w / (2 * π)) + C ∧
        ∀ t ∈ Icc 0 T, ∃ z ∈ S, ‖y t - z‖ < ε := by
  classical
  obtain ⟨B, hB, h⟩ := finite_interval_samples hw hy hε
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

end ManyBody.UnitaryFlow

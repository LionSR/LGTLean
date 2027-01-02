/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Invariant functions and functions with a small support

Let `act k`, `k ∈ K`, be transformations of a measure space `(X, π)` that preserve `π`.

* `LGT.invariantL2`: the functions in `L²(X)` that are invariant under all `act k`.
* `LGT.supportedL2`: the functions in `L²(X)` that vanish outside of a set `S`.
* `LGT.sq_norm_inner_le`: let `ν` be a probability measure on `K`. **If for every `x` the set of the
  `k` with `act k x ∈ S` has at most the measure `θ`, then `|⟨φ, ψ⟩|² ≤ θ ‖φ‖² ‖ψ‖²` for `φ`
  invariant and `ψ` with support in `S`.**

*Proof.* The integral of `|φ|²` over `S` is that over the set `{x : act k x ∈ S}`, for every `k`.
The mean over `k` is the integral of `ν {k : act k x ∈ S} |φ x|²`.

For a compact group that acts on itself this is the statement that a function concentrated in a
small ball has a small mean. The file mentions no gauge theory.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace NNReal

noncomputable section

namespace LGT

variable {K X : Type*} [MeasurableSpace K] [MeasurableSpace X] {π : Measure X} {act : K → X → X}

/-- The functions in `L²(X)` that are invariant under transformations that preserve the measure. -/
def invariantL2 (hact : ∀ k, MeasurePreserving (act k) π π) : Submodule ℂ (Lp ℂ 2 π) where
  carrier := {f | ∀ k, Lp.compMeasurePreservingₗᵢ ℂ (act k) (hact k) f = f}
  add_mem' hf hg k := by rw [map_add, hf k, hg k]
  zero_mem' k := map_zero _
  smul_mem' c f hf k := by rw [map_smul, hf k]

/-- The functions in `L²(X)` that vanish outside of `S`. -/
def supportedL2 (π : Measure X) (S : Set X) : Submodule ℂ (Lp ℂ 2 π) :=
  LinearMap.ker (LpToLpRestrictCLM X ℂ ℂ π 2 Sᶜ).toLinearMap

omit [MeasurableSpace K] in
theorem mem_invariantL2_iff {hact : ∀ k, MeasurePreserving (act k) π π} {f : Lp ℂ 2 π} :
    f ∈ invariantL2 hact ↔ ∀ k, f ∘ act k =ᵐ[π] f := by
  refine forall_congr' fun k ↦ ?_
  have h1 := Lp.coeFn_compMeasurePreserving f (hact k)
  refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext (h1.trans h)⟩
  have h2 : Lp.compMeasurePreserving (act k) (hact k) f = f := h
  rw [h2] at h1
  exact h1.symm

theorem mem_supportedL2_iff {S : Set X} (hS : MeasurableSet S) {f : Lp ℂ 2 π} :
    f ∈ supportedL2 π S ↔ ∀ᵐ x ∂π, x ∉ S → f x = 0 := by
  have h1 := LpToLpRestrictCLM_coeFn (𝕜 := ℂ) (p := 2) (μ := π) Sᶜ f
  have h2 : f ∈ supportedL2 π S ↔ LpToLpRestrictCLM X ℂ ℂ π 2 Sᶜ f = 0 := Iff.rfl
  rw [h2, Lp.eq_zero_iff_ae_eq_zero]
  refine Iff.trans ⟨fun h ↦ h1.symm.trans h, fun h ↦ h1.trans h⟩ (ae_restrict_iff' hS.compl)

omit [MeasurableSpace K] in
theorem isClosed_invariantL2 (hact : ∀ k, MeasurePreserving (act k) π π) :
    IsClosed (invariantL2 hact : Set (Lp ℂ 2 π)) := by
  have h : (invariantL2 hact : Set (Lp ℂ 2 π)) =
      ⋂ k, {f | Lp.compMeasurePreservingₗᵢ ℂ (act k) (hact k) f = f} := by
    ext f
    simp [invariantL2]
  rw [h]
  exact isClosed_iInter fun k ↦ isClosed_eq (LinearIsometry.continuous _) continuous_id

instance (hact : ∀ k, MeasurePreserving (act k) π π) : CompleteSpace (invariantL2 hact) :=
  (isClosed_invariantL2 hact).completeSpace_coe

instance (S : Set X) : CompleteSpace (supportedL2 π S) :=
  (LpToLpRestrictCLM X ℂ ℂ π 2 Sᶜ).isClosed_ker.completeSpace_coe

/-- The norm in `L²` as an integral. -/
theorem ofReal_sq_norm_L2 (f : Lp ℂ 2 π) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂π := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  · norm_num
  · exact Lp.aestronglyMeasurable f

/-- The integral of an invariant function over a set that most transformations leave. -/
theorem setLIntegral_le_of_invariant [SFinite π] {ν : Measure K} [IsProbabilityMeasure ν]
    (hact : ∀ k, MeasurePreserving (act k) π π) (hm : Measurable fun p : K × X ↦ act p.1 p.2)
    {S : Set X} (hS : MeasurableSet S) {θ : ℝ≥0∞} (hθ : ∀ x, ν {k | act k x ∈ S} ≤ θ)
    {f : Lp ℂ 2 π} (hf : f ∈ invariantL2 hact) :
    ∫⁻ x in S, ‖f x‖ₑ ^ 2 ∂π ≤ θ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂π := by
  set F : X → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ ^ 2 with hF
  have hFm : AEMeasurable F π := (Lp.aestronglyMeasurable f).eNorm.pow_const 2
  have h1 : ∀ k, ∫⁻ x in S, F x ∂π = ∫⁻ x, S.indicator 1 (act k x) * F x ∂π := fun k ↦ by
    have h2 : ∫⁻ x in S, F x ∂π = ∫⁻ x, S.indicator 1 x * F x ∂π := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx]
    have h3 : AEMeasurable (fun x ↦ S.indicator 1 x * F x) (Measure.map (act k) π) := by
      rw [(hact k).map_eq]
      exact ((measurable_one.indicator hS).aemeasurable).mul hFm
    rw [h2]
    conv_lhs => rw [← (hact k).map_eq]
    rw [lintegral_map' h3 (hact k).measurable.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [mem_invariantL2_iff.1 hf k] with x hx
    have hx' : f (act k x) = f x := hx
    simp only [hF, hx']
  have h4 : AEMeasurable (Function.uncurry fun k x ↦ S.indicator 1 (act k x) * F x) (ν.prod π) :=
    (((measurable_one.indicator hS).comp hm).aemeasurable).mul hFm.comp_snd
  calc ∫⁻ x in S, F x ∂π = ∫⁻ k, ∫⁻ x, S.indicator 1 (act k x) * F x ∂π ∂ν := by
        rw [← lintegral_congr h1, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ k, S.indicator 1 (act k x) * F x ∂ν ∂π := lintegral_lintegral_swap h4
    _ ≤ ∫⁻ x, θ * F x ∂π := lintegral_mono fun x ↦ by
        have h5 : Measurable fun k ↦ act k x := hm.comp measurable_prodMk_right
        have h6 : Measurable fun k ↦ S.indicator (1 : X → ℝ≥0∞) (act k x) :=
          (measurable_one.indicator hS).comp h5
        change ∫⁻ k, S.indicator 1 (act k x) * F x ∂ν ≤ θ * F x
        rw [lintegral_mul_const _ h6]
        refine mul_le_mul_left ?_ _
        have h7 : (fun k ↦ S.indicator (1 : X → ℝ≥0∞) (act k x)) =
            ((fun k ↦ act k x) ⁻¹' S).indicator 1 := rfl
        rw [h7, lintegral_indicator_one (h5 hS)]
        exact hθ x
    _ = θ * ∫⁻ x, F x ∂π := lintegral_const_mul'' _ hFm

/-- **An invariant function and a function with a small support are nearly orthogonal.** See the
module docstring. -/
theorem sq_norm_inner_le [SFinite π] {ν : Measure K} [IsProbabilityMeasure ν]
    (hact : ∀ k, MeasurePreserving (act k) π π) (hm : Measurable fun p : K × X ↦ act p.1 p.2)
    {S : Set X} (hS : MeasurableSet S) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : ∀ x, ν {k | act k x ∈ S} ≤ ENNReal.ofReal θ) {f g : Lp ℂ 2 π}
    (hf : f ∈ invariantL2 hact) (hg : g ∈ supportedL2 π S) :
    ‖⟪f, g⟫_ℂ‖ ^ 2 ≤ θ * ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  have h1 : MemLp (S.indicator f) 2 π := (Lp.memLp f).indicator hS.nullMeasurableSet
  set u : Lp ℂ 2 π := h1.toLp _ with hu
  have h2 : ⟪f, g⟫_ℂ = ⟪u, g⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, (mem_supportedL2_iff hS).1 hg] with x hx hx'
    rw [hx]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
    · rw [hx' hxS, inner_zero_right, inner_zero_right]
  have h3 : ‖u‖ ^ 2 ≤ θ * ‖f‖ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_sq_norm_L2, ENNReal.ofReal_mul hθ0,
      ofReal_sq_norm_L2]
    refine le_trans (le_of_eq ?_) (setLIntegral_le_of_invariant hact hm hS hθ hf)
    rw [← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxS : x ∈ S <;> simp [hxS]
  rw [h2]
  calc ‖⟪u, g⟫_ℂ‖ ^ 2 ≤ (‖u‖ * ‖g‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = ‖u‖ ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

/-! ### Indicators -/

omit [MeasurableSpace K] in
/-- The indicator of an invariant set is invariant. -/
theorem indicator_mem_invariantL2 (hact : ∀ k, MeasurePreserving (act k) π π) {S : Set X}
    (hS : MeasurableSet S) (hμ : π S ≠ ∞) (h : ∀ k x, act k x ∈ S ↔ x ∈ S) :
    indicatorConstLp 2 hS hμ (1 : ℂ) ∈ invariantL2 hact := mem_invariantL2_iff.2 fun k ↦ by
  have h1 := indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hμ) (c := (1 : ℂ))
  filter_upwards [h1, (hact k).quasiMeasurePreserving.ae h1] with x hx hx'
  rw [Function.comp_apply, hx, hx']
  by_cases hxS : x ∈ S
  · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem ((h k x).2 hxS)]
  · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem fun h' ↦ hxS ((h k x).1 h')]

/-- The indicator of a subset. -/
theorem indicator_mem_supportedL2 {S T : Set X} (hS : MeasurableSet S) (hμ : π S ≠ ∞)
    (hT : MeasurableSet T) (h : S ⊆ T) :
    indicatorConstLp 2 hS hμ (1 : ℂ) ∈ supportedL2 π T := (mem_supportedL2_iff hT).2 <| by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hμ) (c := (1 : ℂ))]
    with x hx hxT
  rw [hx, Set.indicator_of_notMem fun h' ↦ hxT (h h')]

theorem indicator_ne_zero {S : Set X} (hS : MeasurableSet S) (hμ : π S ≠ ∞) (h : π S ≠ 0) :
    indicatorConstLp 2 hS hμ (1 : ℂ) ≠ 0 := fun h0 ↦ by
  have h1 := norm_indicatorConstLp (p := 2) (hs := hS) (hμs := hμ) (c := (1 : ℂ)) two_ne_zero
    ENNReal.ofNat_ne_top
  rw [h0, norm_zero, norm_one, one_mul] at h1
  have h2 : 0 < π.real S := ENNReal.toReal_pos h hμ
  exact (Real.rpow_pos_of_pos h2 _).ne h1

end LGT

end

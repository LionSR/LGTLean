/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Topology

/-!
# Absolute continuity of the image of the Lebesgue measure under an analytic function

If `f : ℝ → ℝ` is real analytic and not constant, then the preimage under `f` of every Lebesgue null
set is a null set (`LGT.quasiMeasurePreserving_of_analytic`). The zeros of the derivative are
isolated, hence a null set, and near every other point `f` has a differentiable inverse, which maps
null sets to null sets.

## Main results

* `LGT.quasiMeasurePreserving_of_analytic`.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace LGT

/-- Let `f : ℝ → ℝ` be strictly differentiable at every point. For a null set `s`, the set of the
points `x` with `f x ∈ s` and `f' x ≠ 0` is null. -/
theorem measure_regular_preimage_eq_zero {f : ℝ → ℝ}
    (hf : ∀ x, HasStrictDerivAt f (deriv f x) x) {s : Set ℝ} (hs : volume s = 0) :
    volume {x | deriv f x ≠ 0 ∧ f x ∈ s} = 0 := by
  let t := {x | deriv f x ≠ 0 ∧ f x ∈ s}
  refine measure_null_of_locally_null t fun x hx ↦ ?_
  let g := (hf x).localInverse f (deriv f x) x hx.1
  let u := {z | ∀ᶠ y in 𝓝 z, g (f y) = y} ∩ t
  have hu : u ∈ 𝓝[t] x := inter_mem
    (mem_nhdsWithin_of_mem_nhds ((hf x).eventually_left_inverse hx.1).eventually_nhds)
    self_mem_nhdsWithin
  have hd : DifferentiableOn ℝ g (f '' u) := by
    rintro _ ⟨z, hz, rfl⟩
    have hd := (hf z).to_local_left_inverse hz.2.1 hz.1
    exact hd.hasDerivAt.differentiableAt.differentiableWithinAt
  refine ⟨u, hu, measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
      (measure_mono_null (image_subset_iff.2 fun _ hz ↦ hz.2.2) hs))⟩
  exact fun z hz ↦ ⟨f z, mem_image_of_mem f hz, hz.1.self_of_nhds⟩

/-- A real analytic function on `ℝ` that is not identically zero is nonzero almost everywhere. -/
theorem ae_ne_zero_of_analytic {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    {a : ℝ} (ha : f a ≠ 0) : ∀ᵐ x ∂volume, f x ≠ 0 := by
  have h := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
    (fun h ↦ ha (h (mem_univ a)))
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
  exact ae_restrict_le_codiscreteWithin MeasurableSet.univ h

/-- A nonconstant real analytic function on the line pulls back Lebesgue
null sets to Lebesgue null sets. -/
theorem quasiMeasurePreserving_of_analytic {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    {a b : ℝ} (hab : f a ≠ f b) : QuasiMeasurePreserving f volume volume := by
  have hd : Differentiable ℝ f := differentiableOn_univ.mp hf.differentiableOn
  obtain ⟨c, hc⟩ : ∃ c, deriv f c ≠ 0 := by
    by_contra! h
    exact hab (is_const_of_deriv_eq_zero hd h a b)
  have hreg := ae_ne_zero_of_analytic hf.deriv hc
  refine ⟨hd.continuous.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hm hs ↦ ?_⟩
  rw [Measure.map_apply hd.continuous.measurable hm]
  have h0 := measure_regular_preimage_eq_zero (fun x ↦ (hf x (mem_univ x)).hasStrictDerivAt) hs
  apply measure_mono_null_ae _ h0
  filter_upwards [hreg] with x hx using fun h ↦ ⟨hx, h⟩

end LGT

end

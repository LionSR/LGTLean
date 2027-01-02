/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The probability law of a real observable

Let `(T, μ)` be a measure space, `f : T → ℂ` a wave function with `∫ |f|² dμ = 1`, and `a : T → ℝ` a
measurable function. The measurement of the observable "multiplication by `a`" in the state `f` has
as its law the image under `a` of the probability measure `|f|² dμ`. This file defines this law and
computes its characteristic function, `ξ ↦ ∫ e^{iξ a(t)} |f t|² dμ(t)`. The two cases of interest
are `f ∈ L²(μ)` with `‖f‖ = 1` and the coefficients `f t = ⟪b t, x⟫` of a unit vector `x` in a
Hilbert basis `b`, where `μ` is the counting measure.

## Main definitions

* `ManyBody.observationLaw`: the law of `a` in the state `f`.

## Main results

* `ManyBody.charFun_observationLaw`: the characteristic function as an integral.
* `ManyBody.charFun_observationLaw_basis`: the characteristic function as a sum over a basis.
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace ManyBody

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

/-- The law of the observable `a` in the state `f`: the image under `a` of the measure `|f|² dμ`, a
probability measure on `ℝ` because `∫ |f|² dμ = 1`. -/
def observationLaw (μ : Measure T) (f : T → ℂ)
    (hf : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂μ = 1) {a : T → ℝ} (ha : Measurable a) :
    ProbabilityMeasure ℝ :=
  ⟨Measure.map a (μ.withDensity fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2)), ⟨by
    rw [Measure.map_apply ha MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf]⟩⟩

/-- The characteristic function of the law of `a` in the state `f` is
`ξ ↦ ∫ e^{iξ a(t)} |f t|² dμ(t)`. -/
theorem charFun_observationLaw {f : T → ℂ} (hm : Measurable f)
    (hf : ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂μ = 1) {a : T → ℝ} (ha : Measurable a) (ξ : ℝ) :
    charFun (observationLaw μ f hf ha) ξ =
      ∫ t, Complex.exp ((ξ * a t : ℝ) * Complex.I) * (‖f t‖ ^ 2 : ℝ) ∂μ := by
  rw [charFun_apply_real]
  rw [observationLaw, ProbabilityMeasure.coe_mk]
  rw [integral_map ha.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (hm.norm.pow_const 2).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm, Complex.ofReal_mul])

/-- If `f ∈ L²(μ)` has norm one, then `∫ |f|² dμ = 1`. -/
theorem lintegral_sq_one_of_norm_eq_one {f : Lp ℂ 2 μ} (hf : ‖f‖ = 1) :
    (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂μ) = 1 := by
  have hm : MemLp (fun t ↦ f t) ((2 : ℕ) : ℝ≥0∞) μ := by
    push_cast
    exact Lp.memLp _
  rw [← ofReal_integral_eq_lintegral_ofReal (hm.integrable_norm_pow (by decide))
    (Eventually.of_forall fun t ↦ sq_nonneg _)]
  have h : ((∫ t, ‖f t‖ ^ 2 ∂μ : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    have he := L2.inner_def (𝕜 := ℂ) f f
    rw [inner_self_eq_norm_sq_to_K, hf] at he
    simpa only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow, RCLike.ofReal_one,
      one_pow] using! he.symm
  rw [show (∫ t, ‖f t‖ ^ 2 ∂μ) = 1 by exact_mod_cast h, ENNReal.ofReal_one]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [MeasurableSingletonClass T]

/-- If `‖x‖ = 1`, the squared moduli of the coefficients of `x` in a Hilbert basis have sum one. -/
theorem lintegral_sq_one_basis (b : HilbertBasis T ℂ K) {x : K} (hx : ‖x‖ = 1) :
    (∫⁻ t, ENNReal.ofReal (‖⟪b t, x⟫_ℂ‖ ^ 2) ∂Measure.count) = 1 := by
  rw [lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ sq_nonneg _)
    (b.summable_norm_inner_sq x), b.tsum_norm_inner_sq, hx, one_pow, ENNReal.ofReal_one]

/-- For a countable Hilbert basis `b`, a unit vector `x` and an observable that is diagonal in `b`
with the eigenvalues `a t`, the characteristic function of its law in the state `x` is
`ξ ↦ ∑ t, e^{iξ a(t)} |⟪b t, x⟫|²`. -/
theorem charFun_observationLaw_basis [Countable T] (b : HilbertBasis T ℂ K) {x : K} (hx : ‖x‖ = 1)
    {a : T → ℝ} (ha : Measurable a) (ξ : ℝ) :
    charFun (observationLaw Measure.count (fun t ↦ ⟪b t, x⟫_ℂ)
      (lintegral_sq_one_basis b hx) ha) ξ =
      ∑' t, Complex.exp ((ξ * a t : ℝ) * Complex.I) * (‖⟪b t, x⟫_ℂ‖ ^ 2 : ℝ) := by
  rw [charFun_observationLaw (measurable_of_countable _), integral_countable]
  · simp [Measure.real]
  · rw [integrable_count_iff]
    simpa [Complex.norm_exp] using b.summable_norm_inner_sq x

end ManyBody

end

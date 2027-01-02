/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitLaw

/-!
# Restricting a spectral wave to a set of energies

For a finite measure `μ` on `ℝ` the functions `e ↦ e^{-ite}` in `L²(μ)`
(`ManyBody.UnitaryFlow.energyWave μ t`) represent the orbit `e^{-itH} x` of a vector with the
spectral measure `μ`. This file multiplies them by the indicator function of a measurable set `A` of
energies. The inner products of the restricted functions are those for the restriction of `μ` to
`A`, and the squared norm of the difference to the full function is `μ(Aᶜ)` at all times.

## Main definitions

* `ManyBody.UnitaryFlow.energyPart`: the restricted function.

## Main results

* `ManyBody.UnitaryFlow.inner_energyPart`: the inner products at two times.
* `ManyBody.UnitaryFlow.norm_sq_sub_energyPart`: the error of the restriction.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {A B : Set ℝ}

/-- The function that is `e^{-ite}` for `e ∈ A` and zero otherwise, as an element of `L²(μ)`. -/
def energyPart (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A) (t : ℝ) :
    Lp ℂ 2 μ :=
  ((memLp_energyPhase μ t).indicator hA.nullMeasurableSet).toLp _

theorem coe_energyPart (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A) (t : ℝ) :
    energyPart μ hA t =ᵐ[μ] A.indicator (energyPhase t) :=
  ((memLp_energyPhase μ t).indicator hA.nullMeasurableSet).coeFn_toLp

/-- The inner product of the restrictions to `A` at the times `s` and `t` is
`∫_A e^{i(s - t)e} dμ(e)`. -/
theorem inner_energyPart (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A) (s t : ℝ) :
    ⟪energyPart μ hA s, energyPart μ hA t⟫_ℂ = charFun (μ.restrict A) (s - t) := by
  rw [L2.inner_def, charFun_apply_real, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [coe_energyPart μ hA s, coe_energyPart μ hA t] with e hs ht
  by_cases he : e ∈ A
  · simp only [hs, ht, indicator_of_mem he, RCLike.inner_apply, energyPhase,
      ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  · simp only [hs, ht, indicator_of_notMem he, inner_zero_left]

/-- The squared norm of the restriction to `A` is `μ(A)`. -/
theorem norm_sq_energyPart (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A) (t : ℝ) :
    ‖energyPart μ hA t‖ ^ 2 = μ.real A := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_energyPart, sub_self, charFun_zero,
    measureReal_restrict_apply_univ]
  rfl

/-- The squared distance of `e ↦ e^{-ite}` to its restriction to `A` is `μ(Aᶜ)`, for every `t`. -/
theorem norm_sq_sub_energyPart (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A) (t : ℝ) :
    ‖energyWave μ t - energyPart μ hA t‖ ^ 2 = μ.real Aᶜ := by
  suffices energyWave μ t - energyPart μ hA t = energyPart μ hA.compl t by
    rw [this, norm_sq_energyPart]
  apply Lp.ext
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [coe_energyWave μ t, coe_energyPart μ hA t,
    coe_energyPart μ hA.compl t] with e he ha hb
  by_cases h : e ∈ A <;> simp [he, ha, hb, h]

/-- The restriction to a union of disjoint sets is the sum of the restrictions. -/
theorem energyPart_union (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : Disjoint A B) (t : ℝ) :
    energyPart μ (hA.union hB) t = energyPart μ hA t + energyPart μ hB t := by
  apply Lp.ext
  refine (coe_energyPart μ _ _).trans (EventuallyEq.symm ?_)
  apply (Lp.coeFn_add _ _).trans
  filter_upwards [coe_energyPart μ hA t, coe_energyPart μ hB t] with e ha hb
  rw [Pi.add_apply, ha, hb, indicator_union_of_disjoint h]

@[simp] theorem energyPart_empty (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    energyPart μ MeasurableSet.empty t = 0 := by
  apply Lp.ext
  exact (coe_energyPart μ _ _).trans (by
    simp only [Set.indicator_empty]
    exact (Lp.coeFn_zero ℂ 2 μ).symm)

end ManyBody.UnitaryFlow

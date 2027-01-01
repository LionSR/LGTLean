/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrbitLaw

/-!
# Cutting a spectral trajectory

Keep the same ambient Hilbert space when a trajectory in the cyclic
representation is restricted to a set of energies. The squared error
is exactly the omitted mass, uniformly in time.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {A B : Set ℝ}

/-- The part of the spectral wave on a measurable set. -/
def energyPart (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A) (t : ℝ) :
    Lp ℂ 2 μ :=
  ((memLp_energyPhase μ t).indicator hA.nullMeasurableSet).toLp _

theorem coe_energyPart (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A) (t : ℝ) :
    energyPart μ hA t =ᵐ[μ] A.indicator (energyPhase t) :=
  ((memLp_energyPhase μ t).indicator hA.nullMeasurableSet).coeFn_toLp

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

theorem norm_sq_energyPart (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A) (t : ℝ) :
    ‖energyPart μ hA t‖ ^ 2 = μ.real A := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_energyPart, sub_self, charFun_zero,
    measureReal_restrict_apply_univ]
  rfl

theorem norm_sq_sub_energyPart (μ : Measure ℝ) [IsFiniteMeasure μ] (hA : MeasurableSet A) (t : ℝ) :
    ‖energyWave μ t - energyPart μ hA t‖ ^ 2 = μ.real Aᶜ := by
  suffices energyWave μ t - energyPart μ hA t = energyPart μ hA.compl t by
    rw [this, norm_sq_energyPart]
  apply Lp.ext
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [coe_energyWave μ t, coe_energyPart μ hA t,
    coe_energyPart μ hA.compl t] with e he ha hb
  by_cases h : e ∈ A <;> simp [he, ha, hb, h]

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

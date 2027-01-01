/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EnergyWidth
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# When the width vanishes

At positive loss the width is zero precisely when the entire absolutely
continuous part of the law can be omitted. The equality case matters
since the sets defining the width are required to miss strictly less
mass than the specified loss.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace ManyBody.UnitaryFlow

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {η : ℝ}

/-- No absolutely continuous part of mass greater than the loss can be
concentrated on sets of arbitrarily small Lebesgue measure. -/
theorem mass_le_of_energyWidth_eq_zero (hη : 0 < η) (h : energyWidth μ η = 0)
    (hν : ν ≤ μ) (ha : ν ≪ volume) :
    ν.real univ ≤ η := by
  by_contra! hη'
  have hf : (∫⁻ e, ν.rnDeriv volume e ∂volume) ≠ ∞ := by
    rw [Measure.lintegral_rnDeriv ha]
    exact measure_ne_top _ _
  obtain ⟨δ, hδ, hd⟩ := exists_pos_setLIntegral_lt_of_measure_lt hf
    (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hη'))
  obtain ⟨d, hd₀, hd'⟩ := exists_between hδ
  have hd₁ := hd'.ne_top
  obtain ⟨A, hA, hfA, he, hw⟩ := exists_set_of_energyWidth_lt hη
    (show energyWidth μ η < d.toReal from h.trans_lt (ENNReal.toReal_pos hd₀.ne' hd₁))
  have hl : ν.real A < ν.real univ - η := by
    have hu := hd A (((ENNReal.toReal_lt_toReal hfA hd₁).mp hw).trans hd')
    rw [← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq _ _ ha] at hu
    exact ENNReal.toReal_lt_of_lt_ofReal hu
  have he' : ν.real Aᶜ < η := (ENNReal.toReal_mono (measure_ne_top μ _) (hν _)).trans_lt he
  rw [measureReal_compl hA] at he'
  linarith

/-- This test does not require the singular component to be atomic. -/
theorem energyWidth_eq_zero_iff (hη : 0 < η) :
    energyWidth μ η = 0 ↔
      ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν ≤ μ → ν ≪ volume → ν.real univ ≤ η := by
  refine ⟨fun h _ _ hν ha ↦ mass_le_of_energyWidth_eq_zero hη h hν ha, fun H ↦ ?_⟩
  apply le_antisymm _ (energyWidth_nonneg _ _)
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  obtain ⟨ν, a, w, c, hf, -, hc, hν, hρ, hm⟩ :=
    exists_submeasure_of_lt_energyWidth hη hr hr'
  have ha : ν ≪ volume := by
    refine (Measure.absolutelyContinuous_of_le hρ).trans ?_
    exact Measure.absolutelyContinuous_restrict.smul_left _
  linarith [H ν hf hν ha, mul_pos hc hr]

/-- For a measure absolutely continuous outside a null set, the threshold
is simply the mass outside that set. -/
theorem energyWidth_eq_zero_iff_of_restrict {F : Set ℝ} (hη : 0 < η)
    (hf : MeasurableSet F) (h₀ : volume F = 0) (ha : μ.restrict Fᶜ ≪ volume) :
    energyWidth μ η = 0 ↔ μ.real Fᶜ ≤ η := by
  rw [energyWidth_eq_zero_iff hη]
  constructor
  · intro H
    simpa using H (μ.restrict Fᶜ) inferInstance Measure.restrict_le_self ha
  · intro h ν hν hle hac
    have hz : ν.real F = 0 := by simp [Measure.real_def, hac h₀]
    have hb : ν.real Fᶜ ≤ η := (ENNReal.toReal_mono (measure_ne_top μ _) (hle Fᶜ)).trans h
    simpa [measureReal_compl hf, hz] using hb

end ManyBody.UnitaryFlow

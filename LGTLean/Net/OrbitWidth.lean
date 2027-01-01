/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BesselSamples
import LGTLean.Net.EnergyWidth

/-!
# Width as a lower bound at every time horizon

The dual description of the width removes both the density cutoff and
the bounded interval from the count of Bessel samples.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {U : UnitaryFlow K} {x : K} {T ε : ℝ}

/-- The length of time times the least energy width at loss `ε²` is at
most `2π` times the minimum dimension, even before taking a limit. -/
theorem orbitDimension_lower_of_energyWidth
    (hx : ∀ t, ⟪x, U t x⟫_ℂ = charFun μ (-t)) (hε : 0 < ε) (hT : 0 ≤ T) :
    T * energyWidth μ (ε ^ 2) ≤ 2 * π * U.orbitDimension x T ε := by
  rcases hT.eq_or_lt with hT | hT
  · rw [← hT, zero_mul]
    positivity
  rw [mul_comm T, ← le_div_iff₀ hT]
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  rcases le_or_gt r 0 with h | h
  · exact h.trans (by positivity)
  obtain ⟨ν, a, w, c, hν, hw, hc, h₁, h₂, hm⟩ :=
    exists_submeasure_of_lt_energyWidth (by positivity) h hr
  have hb := orbitDimension_lower_of_submeasure hx h₁ hc hw h₂ hε hT.le
  rw [le_div_iff₀ hT]
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_lt_mul_of_pos_left hm hT]

end ManyBody.UnitaryFlow

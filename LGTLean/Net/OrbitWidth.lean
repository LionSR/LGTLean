/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BesselSamples
import LGTLean.Net.EnergyWidth

/-!
# The dimension of a time orbit and the width of the energy distribution

Let `U t = e^{-itH}` be a strongly continuous unitary group on a complex Hilbert space, `x` a
vector, and `μ` its energy distribution, `⟨x, U t x⟩ = ∫ e^{-ite} dμ(e)`. Let `d(T, ε)` be the
smallest dimension of a subspace that contains, for every `t ∈ [0, T]`, a vector within `ε` of
`U t x` (`ManyBody.UnitaryFlow.orbitDimension`). Let `w(η)` be the infimum of the Lebesgue measures
of the sets that leave less than the mass `η` of `μ` outside (`ManyBody.UnitaryFlow.energyWidth`).
Then `T w(ε²) ≤ 2π d(T, ε)` for all `T ≥ 0` and `ε > 0`
(`ManyBody.UnitaryFlow.orbitDimension_lower_of_energyWidth`).

The corresponding bound for a part of `μ` with a bounded density on a bounded interval is in
`LGTLean/Net/BesselSamples.lean`; the dual description of `w` in `LGTLean/Net/EnergyWidth.lean`
gives the general case.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {U : UnitaryFlow K} {x : K} {T ε : ℝ}

/-- **`T w(ε²) ≤ 2π d(T, ε)`** for every `T ≥ 0` and `ε > 0`: the time times the width of the energy
distribution at the loss `ε²` is at most `2π` times the dimension that is necessary to approximate
the orbit on `[0, T]` up to `ε`. -/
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

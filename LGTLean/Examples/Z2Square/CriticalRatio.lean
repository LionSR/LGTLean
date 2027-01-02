/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingColumnCriterion
import LGTLean.Examples.Z2Square.CriticalPoint

/-!
# A lower bound on the critical coupling of the square `ℤ₂` theory

For `H = a ∑ (1 - X) - b ∑ W` the torus has topological order whenever
`4 a < b`. With the convention `b = 2 |β|` in `docs/conjectures/z2_phase_diagram.md`,
Section 1, the critical ratio `l` of `a` to `|β|` is at least `1/2`.
The estimate comes from the time column of one dual spin.
-/

noncomputable section

namespace LGT.Z2

open GroupElement

/-- A sufficient condition for the four low levels and the uniform gap of
`HasTopologicalOrder` in the normalization of `docs/conjectures/z2_phase_diagram.md`,
Section 1. -/
theorem hasTopologicalOrder_of_four_mul_lt {a b : ℝ} (ha : 0 ≤ a) (hab : 4 * a < b) :
    HasTopologicalOrder a b := by
  have hb : -(b / 2) < 0 := by linarith
  have hc := hasFiniteCriterion_of_two_mul_lt ha hb (by rw [abs_of_neg hb]; linarith)
  simpa only [show -(2 * -(b / 2)) = b by ring] using
    hasTopologicalOrder_of_criterion ha hb hc

/-- Any positive critical ratio characterizing topological order in the sense of
`docs/conjectures/z2_phase_diagram.md`, Section 1, is at least one half. -/
theorem half_le_criticalRatio {l : ℝ} (hl : 0 < l)
    (h : ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|)) : 1 / 2 ≤ l := by
  by_contra! hlt
  have hc := (h hl (show (-1 : ℝ) < 0 by norm_num)).mp
    (hasTopologicalOrder_of_four_mul_lt hl.le (by norm_num; linarith))
  norm_num at hc

/-- The phase diagram of `exists_topologicalOrder_iff` with the explicit lower bound
on the critical ratio in `docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem exists_topologicalOrder_iff_half_le : ∃ l : ℝ, 1 / 2 ≤ l ∧
    ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → HasFrustrationGap a (2 * |β|) ∧ HasBoundedEnergy a β) ∧
    (l * |β| < a → HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β) := by
  obtain ⟨l, hl, h⟩ := exists_topologicalOrder_iff
  exact ⟨l, half_le_criticalRatio hl (fun ha hβ ↦ (h ha hβ).1), h⟩

end LGT.Z2

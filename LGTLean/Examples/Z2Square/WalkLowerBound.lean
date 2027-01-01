/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingWalkCriterion
import LGTLean.Examples.Z2Square.CriticalUpperBound

/-!
# The square `ℤ₂` theory has topological order for `625 a < 172 b`

A bound on paths in the space-time Ising model improves the one-column
estimate `4 a < b`. In the convention `b = 2 |β|` of
`docs/conjectures/z2_phase_diagram.md`, Section 1, the critical ratio
therefore lies in `[344/625, 2]`. The strict inequality on the couplings
is essential to this deduction.
-/

namespace LGT.Z2

open GroupElement

/-- A sufficient condition for four exponentially close low levels and a uniform
gap above them, in the notation of `docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem hasTopologicalOrder_of_walk {a b : ℝ} (ha : 0 ≤ a) (hab : 625 * a < 172 * b) :
    HasTopologicalOrder a b := by
  have hb : -(b / 2) < 0 := by linarith
  have hc := hasFiniteCriterion_of_walk ha hb (by rw [abs_of_neg hb]; linarith)
  simpa only [show -(2 * -(b / 2)) = b by ring] using
    hasTopologicalOrder_of_criterion ha hb hc

/-- A lower bound for any critical ratio characterizing topological order as in
`docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem walk_le_criticalRatio {l : ℝ} (hl : 0 < l)
    (h : ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|)) : 344 / 625 ≤ l := by
  by_contra! hlt
  have ht := h hl (show (-1 : ℝ) < 0 by norm_num)
  norm_num at ht
  exact ht (hasTopologicalOrder_of_walk hl.le (by linarith))

/-- The phase diagram in Section 1 of `docs/conjectures/z2_phase_diagram.md`
with the walk lower bound and the chain upper bound on the same critical ratio. -/
theorem exists_topologicalOrder_iff_walk :
    ∃ l : ℝ, 344 / 625 ≤ l ∧ l ≤ 2 ∧
      ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → HasFrustrationGap a (2 * |β|) ∧ HasBoundedEnergy a β) ∧
      (l * |β| < a → HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β) := by
  obtain ⟨l, hl, h⟩ := exists_topologicalOrder_iff
  exact ⟨l, walk_le_criticalRatio hl (fun ha hβ ↦ (h ha hβ).1),
    criticalRatio_le_two (fun ha hβ ↦ (h ha hβ).1), h⟩

end LGT.Z2

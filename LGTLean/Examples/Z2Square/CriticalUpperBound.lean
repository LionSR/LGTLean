/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.ChainComparison
import LGTLean.Examples.Z2Square.CriticalPoint

/-!
# An upper bound on the critical coupling of the square `ℤ₂` theory

Write `H = a ∑ (1 - X) - b ∑ W` for the physical Hamiltonian. For `b ≤ a`,
`b > 0`, topological order is impossible. For `b < a` the electric flux has
positive tension and two static charges are linearly confined. This gives
the upper bound `2` for the critical ratio `l` of `a` to `|β|`, with
`b = 2 |β|` as in `docs/conjectures/z2_phase_diagram.md`, Section 1.

The proof uses the end of one open chain in the dual Ising model. At `b = a`
the chain bound vanishes. We use the absence of the finite criterion at every
larger `a` to include equality in the exclusion of topological order.
-/

namespace LGT.Z2

open GroupElement Ising.Boundary

/-- At every larger electric coupling the dual Ising model retains longitudinal
magnetization. This suffices to exclude topological order even at equality. -/
theorem not_hasTopologicalOrder_of_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ¬ HasTopologicalOrder a b := by
  let β := -(b / 2)
  have hβ : β < 0 := by dsimp [β]; linarith
  have he : b = -(2 * β) := by dsimp [β]; ring
  rw [he]
  refine not_hasTopologicalOrder_of (hb.trans_le hba) hβ ?_
  intro a' ha' hc
  exact no_residual_of_criterion ((hb.trans_le hba).trans ha').le hβ hc he
    (residual_of_lt hb.le (hba.trans_lt ha'))

/-- A critical ratio characterizing topological order as in Section 1 of
`docs/conjectures/z2_phase_diagram.md` is at most two. -/
theorem criticalRatio_le_two {l : ℝ}
    (h : ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|)) : l ≤ 2 := by
  have ht := h (show (0 : ℝ) < 2 by norm_num) (show (-1 : ℝ) < 0 by norm_num)
  norm_num at ht
  exact le_of_not_gt fun hlt ↦ not_hasTopologicalOrder_of_le (by norm_num) le_rfl (ht.mpr hlt)

/-- A sufficient condition for flux tension and linear confinement on large tori
in the conventions of `exists_topologicalOrder_iff`. -/
theorem tension_and_confinement_of_lt {a β : ℝ} (hβ : β < 0) (hba : 2 * |β| < a) :
    HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β := by
  obtain ⟨l, _, h⟩ := exists_topologicalOrder_iff
  have hl := criticalRatio_le_two (l := l) (fun ha hβ ↦ (h ha hβ).1)
  have ha := lt_trans (show 0 < 2 * |β| by have := hβ.ne; positivity) hba
  exact (h ha hβ).2.2 ((mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans_lt hba)

end LGT.Z2

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.ChainComparison
import LGTLean.Examples.Z2Square.CriticalPoint

/-!
# No topological order of the `ℤ₂` gauge theory for `b ≤ a`

Consider the `ℤ₂` gauge theory `H = a Σ_e (1 - X_e) - b Σ_p W_p`, `b > 0`, on the gauge-invariant
states of the `L × L` torus. We prove:

* for `b ≤ a` there is no topological order, that is, there are not four levels exponentially
  close in `L` with a uniform gap above them (`LGT.Z2.HasTopologicalOrder`);
* for `b < a` the electric flux around the torus has an energy proportional to `L`, for large even
  `L`, and two static charges are linearly confined on large tori.

Hence the number `l` such that for `b = 2|β|` topological order is equivalent to `a < l |β|` is at
most `2`; this is the critical ratio of `docs/conjectures/z2_phase_diagram.md`, Section 1.

The dual model is the Ising model in a transverse field. By comparison with one open chain of
spins its magnetization at the end of the chain is positive for `b < a`, which excludes
exponential decay of the correlations. At `b = a` the bound for the chain vanishes; but the
criterion for decay fails for all larger `a`, and this suffices to exclude topological order
(`LGT.Z2.not_hasTopologicalOrder_of`).

## Main results

* `LGT.Z2.not_hasTopologicalOrder_of_le`, `LGT.Z2.criticalRatio_le_two`,
  `LGT.Z2.tension_and_confinement_of_lt`.
-/

namespace LGT.Z2

open GroupElement Ising.Boundary

/-- For `0 < b ≤ a` the `ℤ₂` gauge theory with electric coupling `a` and magnetic coupling `b` has
no topological order on the torus. -/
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

/-- If topological order at `(a, 2|β|)` is equivalent to `a < l |β|` for all `a > 0`, `β < 0`,
then `l ≤ 2`. See Section 1 of `docs/conjectures/z2_phase_diagram.md`. -/
theorem criticalRatio_le_two {l : ℝ}
    (h : ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|)) : l ≤ 2 := by
  have ht := h (show (0 : ℝ) < 2 by norm_num) (show (-1 : ℝ) < 0 by norm_num)
  norm_num at ht
  exact le_of_not_gt fun hlt ↦ not_hasTopologicalOrder_of_le (by norm_num) le_rfl (ht.mpr hlt)

/-- For `β < 0` and `2|β| < a`, with magnetic coupling `2|β|`, the electric flux around tori of
large even side has an energy proportional to the side, and static charges are linearly confined
on large tori. -/
theorem tension_and_confinement_of_lt {a β : ℝ} (hβ : β < 0) (hba : 2 * |β| < a) :
    HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β := by
  obtain ⟨l, _, h⟩ := exists_topologicalOrder_iff
  have hl := criticalRatio_le_two (l := l) (fun ha hβ ↦ (h ha hβ).1)
  have ha := lt_trans (show 0 < 2 * |β| by have := hβ.ne; positivity) hba
  exact (h ha hβ).2.2 ((mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans_lt hba)

end LGT.Z2

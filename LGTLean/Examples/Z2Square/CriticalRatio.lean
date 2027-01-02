/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingColumnCriterion
import LGTLean.Examples.Z2Square.CriticalPoint

/-!
# Topological order of the `ℤ₂` gauge theory for `4a < b`

Consider the `ℤ₂` gauge theory `H = a Σ_e (1 - X_e) - b Σ_p W_p` on the gauge-invariant states of
the `L × L` torus. Topological order (`LGT.Z2.HasTopologicalOrder`) means four eigenstates with
energies exponentially close in `L`, one for each pair of eigenvalues of the 't Hooft loops, and a
gap above them that is uniform in `L`. By `LGT.Z2.exists_topologicalOrder_iff` there is a number
`l`, the critical ratio, such that for `b = 2|β|` it holds if and only if `a < l |β|`. We prove
that it holds whenever `0 ≤ a` and `4a < b`, so that `l ≥ 1/2`.

The dual model is a quantum Ising model, whose correlations are those of a classical Ising model
in space and time. The criterion `LGT.GroupElement.HasFiniteCriterion` for their exponential decay
is verified with a box that contains one dual spin at all times of an interval; the estimate
compares the couplings in space with the decay along this line.

The convention `b = 2|β|` and the critical ratio are those of
`docs/conjectures/z2_phase_diagram.md`, Section 1.

## Main results

* `LGT.Z2.hasTopologicalOrder_of_four_mul_lt`, `LGT.Z2.half_le_criticalRatio`.
-/

noncomputable section

namespace LGT.Z2

open GroupElement

/-- If `0 ≤ a` and `4a < b`, the `ℤ₂` gauge theory with electric coupling `a` and magnetic
coupling `b` has topological order on the torus, in the normalization of
`docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem hasTopologicalOrder_of_four_mul_lt {a b : ℝ} (ha : 0 ≤ a) (hab : 4 * a < b) :
    HasTopologicalOrder a b := by
  have hb : -(b / 2) < 0 := by linarith
  have hc := hasFiniteCriterion_of_two_mul_lt ha hb (by rw [abs_of_neg hb]; linarith)
  simpa only [show -(2 * -(b / 2)) = b by ring] using
    hasTopologicalOrder_of_criterion ha hb hc

/-- If for some `l > 0` topological order at `(a, 2|β|)` is equivalent to `a < l |β|` for all
`a > 0`, `β < 0`, then `l ≥ 1/2`. See `docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem half_le_criticalRatio {l : ℝ} (hl : 0 < l)
    (h : ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|)) : 1 / 2 ≤ l := by
  by_contra! hlt
  have hc := (h hl (show (-1 : ℝ) < 0 by norm_num)).mp
    (hasTopologicalOrder_of_four_mul_lt hl.le (by norm_num; linarith))
  norm_num at hc

/-- There is a number `l ≥ 1/2` such that for all `a > 0`, `β < 0`, with magnetic coupling `2|β|`:
topological order holds if and only if `a < l |β|`; for `a < l |β|` one plaquette with reversed
sign costs a uniform energy and two static charges have bounded energy; for `a > l |β|` the
electric flux around the torus has an energy proportional to `L` and static charges are linearly
confined. See `docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem exists_topologicalOrder_iff_half_le : ∃ l : ℝ, 1 / 2 ≤ l ∧
    ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → HasFrustrationGap a (2 * |β|) ∧ HasBoundedEnergy a β) ∧
    (l * |β| < a → HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β) := by
  obtain ⟨l, hl, h⟩ := exists_topologicalOrder_iff
  exact ⟨l, half_le_criticalRatio hl (fun ha hβ ↦ (h ha hβ).1), h⟩

end LGT.Z2

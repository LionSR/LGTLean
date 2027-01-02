/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingWalkCriterion
import LGTLean.Examples.Z2Square.CriticalUpperBound

/-!
# Topological order of the `ℤ₂` gauge theory for `625a < 172b`

Consider the `ℤ₂` gauge theory `H = a Σ_e (1 - X_e) - b Σ_p W_p` on the gauge-invariant states of
the `L × L` torus. Topological order (`LGT.Z2.HasTopologicalOrder`) means four levels
exponentially close in `L` and a gap above them that is uniform in `L`. We prove it for `0 ≤ a`
and `625a < 172b`, which contains the range `4a < b` of
`LGT.Z2.hasTopologicalOrder_of_four_mul_lt`. Together with `LGT.Z2.criticalRatio_le_two`, the
critical ratio `l`, for which topological order at `b = 2|β|` is equivalent to `a < l |β|`, lies
in the interval `[344/625, 2]`.

The criterion `LGT.GroupElement.HasFiniteCriterion` for the exponential decay of the correlations of
the dual Ising model in space and time is verified by a bound on sums over paths
(`LGT.GroupElement.hasFiniteCriterion_of_walk`). Conventions as in
`docs/conjectures/z2_phase_diagram.md`, Section 1.

## Main results

* `LGT.Z2.hasTopologicalOrder_of_walk`, `LGT.Z2.walk_le_criticalRatio`,
  `LGT.Z2.exists_topologicalOrder_iff_walk`.
-/

namespace LGT.Z2

open GroupElement

/-- If `0 ≤ a` and `625a < 172b`, the `ℤ₂` gauge theory with electric coupling `a` and magnetic
coupling `b` has topological order on the torus. Notation of
`docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem hasTopologicalOrder_of_walk {a b : ℝ} (ha : 0 ≤ a) (hab : 625 * a < 172 * b) :
    HasTopologicalOrder a b := by
  have hb : -(b / 2) < 0 := by linarith
  have hc := hasFiniteCriterion_of_walk ha hb (by rw [abs_of_neg hb]; linarith)
  simpa only [show -(2 * -(b / 2)) = b by ring] using
    hasTopologicalOrder_of_criterion ha hb hc

/-- If for some `l > 0` topological order at `(a, 2|β|)` is equivalent to `a < l |β|` for all
`a > 0`, `β < 0`, then `l ≥ 344/625`. See `docs/conjectures/z2_phase_diagram.md`, Section 1. -/
theorem walk_le_criticalRatio {l : ℝ} (hl : 0 < l)
    (h : ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|)) : 344 / 625 ≤ l := by
  by_contra! hlt
  have ht := h hl (show (-1 : ℝ) < 0 by norm_num)
  norm_num at ht
  exact ht (hasTopologicalOrder_of_walk hl.le (by linarith))

/-- There is a number `l ∈ [344/625, 2]` such that for all `a > 0`, `β < 0`, with magnetic
coupling `2|β|`: topological order holds if and only if `a < l |β|`; for `a < l |β|` a reversed
plaquette costs a uniform energy and two static charges have bounded energy; for `a > l |β|` the
electric flux around the torus has an energy proportional to its length and static charges are
linearly confined. See Section 1 of `docs/conjectures/z2_phase_diagram.md`. -/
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

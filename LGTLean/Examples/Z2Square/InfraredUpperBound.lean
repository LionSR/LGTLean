/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingInfraredOrder
import LGTLean.Examples.Z2Square.FrustrationCost
import LGTLean.Examples.Z2Square.WalkLowerBound

/-!
# An interval for the critical ratio of the square `ℤ₂` theory

For `2 b ≤ 5 a` the cost of reversing any one plaquette on a large even
torus is at most `6000 b/L²`. On the other hand, throughout the phase
with topological order this cost is bounded below by a positive constant.
Thus the critical ratio of `a` to `|β| = b/2` is at most `4/5`.
The walk argument gives the other endpoint of the interval.

This proves bounds for Section 1 of `docs/conjectures/z2_phase_diagram.md`.
The reversed plaquette changes the parity in the dual Ising model. Its
energy gives no upper bound here on the even gap of that model.
-/

namespace LGT.Z2

open GroupElement

/-- At these couplings, reversing a plaquette costs at most a constant
times the reciprocal of the number of plaquettes. -/
theorem frustrationCost_mul_sq_le {L : ℕ} [NeZero L] (hl : Even L) (hL : 50000 ≤ L)
    {a b : ℝ} (hb : 0 < b) (hba : 2 * b ≤ 5 * a) :
    frustrationCost L a b * (L : ℝ) ^ 2 ≤ 6000 * b :=
  Ising.oddGap_mul_sq_le hl hL hb hba (isGreatest_frustrationCost L (by linarith) hb).1

/-- A uniform positive cost of a single reversal is impossible for `2 b ≤ 5 a`. -/
theorem not_hasFrustrationGap_of_infrared {a b : ℝ} (hb : 0 < b) (hba : 2 * b ≤ 5 * a) :
    ¬ HasFrustrationGap a b := by
  rintro ⟨g, hg, L₀, hg'⟩
  have ha : 0 ≤ a := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (6000 * b / g)
  obtain ⟨L, hl, hL, hL₀, hk'⟩ : ∃ L : ℕ, Even L ∧ 50000 ≤ L ∧ L₀ ≤ L ∧ k ≤ L :=
    ⟨2 * (k + L₀ + 50000), even_two_mul _, by omega, by omega, by omega⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨E₀, hE⟩ := exists_isLowestEnergy L ha hb
  have hm : Ising.HasOddGap L a b g := (hasOddGap_iff_frustrated ha hb hE 0).mpr
    (hg' L hL₀ E₀ hE 0)
  have h := Ising.oddGap_mul_sq_le hl hL hb hba hm
  have hkL : (k : ℝ) ≤ (L : ℝ) ^ 2 := by
    have hu : (k : ℝ) ≤ L := by exact_mod_cast hk'
    have hv : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith
  rw [div_lt_iff₀ hg] at hk
  linarith only [hk, h, mul_le_mul_of_nonneg_left hkL hg.le]

/-- At `2 b = 5 a` and beyond there cannot be topological order. -/
theorem not_hasTopologicalOrder_of_infrared {a b : ℝ} (hb : 0 < b) (hba : 2 * b ≤ 5 * a) :
    ¬ HasTopologicalOrder a b := by
  have hβ : -(b / 2) < 0 := by linarith
  obtain ⟨l, _, h⟩ := exists_topologicalOrder_iff
  have ht := h (show 0 < a by linarith) hβ
  rw [show 2 * |-(b / 2)| = b by rw [abs_of_neg hβ]; ring] at ht
  exact fun ho ↦ not_hasFrustrationGap_of_infrared hb hba (ht.2.1 (ht.1.mp ho)).1

/-- The upper bound from Section 1 of `docs/conjectures/z2_phase_diagram.md`
for any ratio characterized by the topological phase. -/
theorem criticalRatio_le_four_fifths {l : ℝ}
    (h : ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|)) : l ≤ 4 / 5 := by
  have ht := h (show (0 : ℝ) < 4 / 5 by norm_num) (show (-1 : ℝ) < 0 by norm_num)
  norm_num at ht
  exact le_of_not_gt fun hlt ↦
    not_hasTopologicalOrder_of_infrared (by norm_num) (by norm_num) (ht.mpr hlt)

/-- The two phases and an interval for their common boundary.
See Section 1 of `docs/conjectures/z2_phase_diagram.md`. -/
theorem exists_topologicalOrder_iff_infrared :
    ∃ l : ℝ, 344 / 625 ≤ l ∧ l ≤ 4 / 5 ∧
      ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → HasFrustrationGap a (2 * |β|) ∧ HasBoundedEnergy a β) ∧
      (l * |β| < a → HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β) := by
  obtain ⟨l, hl, _, h⟩ := exists_topologicalOrder_iff_walk
  exact ⟨l, hl, criticalRatio_le_four_fifths (fun ha hβ ↦ (h ha hβ).1), h⟩

/-- An explicit range of electric flux tension and linear confinement. -/
theorem tension_and_confinement_of_infrared {a β : ℝ} (hβ : β < 0) (hba : 4 / 5 * |β| < a) :
    HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β := by
  obtain ⟨l, _, hl, h⟩ := exists_topologicalOrder_iff_infrared
  have ha := lt_trans (show 0 < 4 / 5 * |β| by have := hβ.ne; positivity) hba
  exact (h ha hβ).2.2 ((mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans_lt hba)

end LGT.Z2

/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingInfraredOrder
import LGTLean.Examples.Z2Square.FrustrationCost
import LGTLean.Examples.Z2Square.WalkLowerBound

/-!
# No topological order of the `ℤ₂` gauge theory for `2b ≤ 5a`

Consider the `ℤ₂` gauge theory `H = a Σ_e (1 - X_e) - b Σ_p W_p`, `b > 0`, on the gauge-invariant
states of the `L × L` torus. Let `frustrationCost L a b` be the increase of the lowest energy if
the sign of the term of one plaquette is reversed (`LGT.Z2.frustrationCost`). We prove for
`2b ≤ 5a` and even `L ≥ 50000`

`frustrationCost L a b ≤ 6000 b / L²`.

In the dual Ising model this is the energy of the lowest state that is odd under the flip of all
spins, and it is small because the infrared bound gives long-range order. With topological order
the cost is bounded below uniformly in `L`. Hence there is no topological order
(`LGT.Z2.HasTopologicalOrder`) for `2b ≤ 5a`, and the critical ratio `l`, for which topological
order at `b = 2|β|` is equivalent to `a < l |β|`, lies in `[344/625, 4/5]`. The lower end is
`LGT.Z2.walk_le_criticalRatio`.

These are bounds for Section 1 of `docs/conjectures/z2_phase_diagram.md`. No upper bound is
obtained for the gap of the states of the dual model that are even under the flip.

## Main results

* `LGT.Z2.frustrationCost_mul_sq_le`, `LGT.Z2.not_hasTopologicalOrder_of_infrared`,
  `LGT.Z2.exists_topologicalOrder_iff_infrared`.
-/

namespace LGT.Z2

open GroupElement

/-- For `b > 0`, `2b ≤ 5a` and even `L ≥ 50000`, reversing the sign of one plaquette raises the
lowest energy on the `L × L` torus by at most `6000 b / L²`. -/
theorem frustrationCost_mul_sq_le {L : ℕ} [NeZero L] (hl : Even L) (hL : 50000 ≤ L)
    {a b : ℝ} (hb : 0 < b) (hba : 2 * b ≤ 5 * a) :
    frustrationCost L a b * (L : ℝ) ^ 2 ≤ 6000 * b :=
  Ising.oddGap_mul_sq_le hl hL hb hba (isGreatest_frustrationCost L (by linarith) hb).1

/-- For `b > 0` and `2b ≤ 5a` the energy cost of reversing one plaquette has no positive lower
bound that is uniform in `L`. -/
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

/-- For `b > 0` and `2b ≤ 5a` the `ℤ₂` gauge theory has no topological order on the torus. -/
theorem not_hasTopologicalOrder_of_infrared {a b : ℝ} (hb : 0 < b) (hba : 2 * b ≤ 5 * a) :
    ¬ HasTopologicalOrder a b := by
  have hβ : -(b / 2) < 0 := by linarith
  obtain ⟨l, _, h⟩ := exists_topologicalOrder_iff
  have ht := h (show 0 < a by linarith) hβ
  rw [show 2 * |-(b / 2)| = b by rw [abs_of_neg hβ]; ring] at ht
  exact fun ho ↦ not_hasFrustrationGap_of_infrared hb hba (ht.2.1 (ht.1.mp ho)).1

/-- If topological order at `(a, 2|β|)` is equivalent to `a < l |β|` for all `a > 0`, `β < 0`,
then `l ≤ 4/5`. See Section 1 of `docs/conjectures/z2_phase_diagram.md`. -/
theorem criticalRatio_le_four_fifths {l : ℝ}
    (h : ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|)) : l ≤ 4 / 5 := by
  have ht := h (show (0 : ℝ) < 4 / 5 by norm_num) (show (-1 : ℝ) < 0 by norm_num)
  norm_num at ht
  exact le_of_not_gt fun hlt ↦
    not_hasTopologicalOrder_of_infrared (by norm_num) (by norm_num) (ht.mpr hlt)

/-- There is a number `l ∈ [344/625, 4/5]` such that for all `a > 0`, `β < 0`, with magnetic
coupling `2|β|`: topological order holds if and only if `a < l |β|`; for `a < l |β|` a reversed
plaquette costs a uniform energy and two static charges have bounded energy; for `a > l |β|` the
electric flux around the torus has an energy proportional to its length and static charges are
linearly confined. See Section 1 of `docs/conjectures/z2_phase_diagram.md`. -/
theorem exists_topologicalOrder_iff_infrared :
    ∃ l : ℝ, 344 / 625 ≤ l ∧ l ≤ 4 / 5 ∧
      ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → HasFrustrationGap a (2 * |β|) ∧ HasBoundedEnergy a β) ∧
      (l * |β| < a → HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β) := by
  obtain ⟨l, hl, _, h⟩ := exists_topologicalOrder_iff_walk
  exact ⟨l, hl, criticalRatio_le_four_fifths (fun ha hβ ↦ (h ha hβ).1), h⟩

/-- For `β < 0` and `(4/5)|β| < a`, with magnetic coupling `2|β|`, the electric flux around tori
of large even side has an energy proportional to the side, and static charges are linearly
confined on large tori. -/
theorem tension_and_confinement_of_infrared {a β : ℝ} (hβ : β < 0) (hba : 4 / 5 * |β| < a) :
    HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β := by
  obtain ⟨l, _, hl, h⟩ := exists_topologicalOrder_iff_infrared
  have ha := lt_trans (show 0 < 4 / 5 * |β| by have := hβ.ne; positivity) hba
  exact (h ha hβ).2.2 ((mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans_lt hba)

end LGT.Z2

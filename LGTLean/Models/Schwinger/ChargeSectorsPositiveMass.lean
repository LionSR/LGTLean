/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.ChargeSectorOrdering
import LGTLean.Models.Schwinger.HeightGap

/-!
# The ordering of the charge sectors for positive mass

arXiv:2409.13510, `main.tex`, lines 375–379, conjectures for the lattice Schwinger model on an
open chain, at `μ = θ = 0`, that the lowest energy `E^{(q)}` of the sector of charge `q` increases
with `|q|`. The source checks this at `N = 10`, `m = g`, `a = 1 / g`.

This file proves the conjecture for every even `N` and every mass `m > 0` with
`w² < (m + ε/2) (3J/2 + ε/2)`, where `ε = √((J/2 + m)² + w²) - (J/2 + m) > 0`,
`J = g² a / 2` and `w = 1 / (2 a)`. It suffices that `2 w² < 3 m J`, that is `1 < 3 m g² a³`.
This includes `m = g`, `a = 1 / g`.

**Scope restriction (the mass):** the source states the conjecture for every mass. For some
negative masses it is false (`LGT.Schwinger.chargeEnergy_neg_one_lt_zero_ten_sites`). For
`m ≥ 0` outside the range above the inequality `E^{(0)} < E^{(-1)}` is not proved here; for
`a = 1 / g` see `LGT.Schwinger.chargeEnergy_ordering_unit_spacing`. See
`docs/paper-gaps/schwinger_charge_sectors.tex` and `docs/conjectures/charge_sector_ordering.md`.

## Main results

* `LGT.Schwinger.chargeEnergy_zero_lt_neg_one` — `E^{(0)} < E^{(-1)}`.
* `LGT.Schwinger.chargeEnergy_ordering` — both halves of the conjecture, in the parameters
  `g, a, m`, if `1 < 3 m g² a³`.
* `LGT.Schwinger.chargeEnergy_ordering_source` — the case `m = g`, `a = 1 / g` of the source.
-/

noncomputable section

namespace LGT

namespace Schwinger

open HeightSystem WalkEnergy

variable {k : ℕ} {J w m : ℝ}

/-- **`E^{(0)} < E^{(-1)}` for every even number of sites**, if `m > 0` and
`w² < (m + ε/2) (3J/2 + ε/2)`, where `ε = √((J/2 + m)² + w²) - (J/2 + m)`. -/
theorem chargeEnergy_zero_lt_neg_one (hJ : 0 ≤ J) (hw : 0 < w) (hm : 0 < m)
    (h : w ^ 2 < (m + (√((J / 2 + m) ^ 2 + w ^ 2) - (J / 2 + m)) / 2) *
      (3 * J / 2 + (√((J / 2 + m) ^ 2 + w ^ 2) - (J / 2 + m)) / 2)) :
    chargeEnergy (2 * k + 1) J w m 0 < chargeEnergy (2 * k + 1) J w m (-1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (chargeEnergy_zero_lt_neg_one_iff hJ hw).mpr (by positivity)
  · have hε : pairGain (J + 2 * m) w = √((J / 2 + m) ^ 2 + w ^ 2) - (J / 2 + m) := by
      rw [pairGain, show (J + 2 * m) / 2 = J / 2 + m by ring]
    have h1 := pairGain_pos (J + 2 * m) hw
    have h2 := windowEnergy_lt (k := k) (m := m) hk hJ hw (by positivity) (by rw [hε]; exact h)
    rw [chargeEnergy_eq _ _ _ _ (by rw [abs_le]; omega),
      chargeEnergy_eq _ _ _ _ (by rw [abs_le]; omega)]
    exact sub_lt_sub_right h2 _

/-- `E^{(0)} < E^{(-1)}` for every even number of sites, if `2 w² < 3 m J`. -/
theorem chargeEnergy_zero_lt_neg_one_of_lt (hJ : 0 < J) (hw : 0 < w) (hm : 0 < m)
    (h : 2 * w ^ 2 < 3 * m * J) :
    chargeEnergy (2 * k + 1) J w m 0 < chargeEnergy (2 * k + 1) J w m (-1) := by
  refine chargeEnergy_zero_lt_neg_one hJ.le hw hm ?_
  have h1 := pairGain_pos (J + 2 * m) hw
  rw [pairGain, show (J + 2 * m) / 2 = J / 2 + m by ring] at h1
  set e := √((J / 2 + m) ^ 2 + w ^ 2) - (J / 2 + m)
  nlinarith [mul_pos hm h1, mul_pos hJ h1, mul_pos h1 h1]

/-- **The conjecture of arXiv:2409.13510, lines 375–379, for `1 < 3 m g² a³`** and every even
number `N = 2 k + 2` of sites: with `J = g² a / 2` and `w = 1 / (2 a)`, the lowest energies of
the charge sectors satisfy `E^{(q)} < E^{(q+1)}` for `0 ≤ q < N / 2` and
`E^{(-q)} < E^{(-q-1)}` for `0 ≤ q < N / 2`. -/
theorem chargeEnergy_ordering {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (hm : 0 < m)
    (h : 1 < 3 * m * g ^ 2 * a ^ 3) {q : ℕ} (hq : q ≤ k) :
    chargeEnergy (2 * k + 1) (g ^ 2 * a / 2) (1 / (2 * a)) m q <
        chargeEnergy (2 * k + 1) (g ^ 2 * a / 2) (1 / (2 * a)) m (q + 1) ∧
      chargeEnergy (2 * k + 1) (g ^ 2 * a / 2) (1 / (2 * a)) m (-q) <
        chargeEnergy (2 * k + 1) (g ^ 2 * a / 2) (1 / (2 * a)) m (-q - 1) := by
  have hJ : 0 < g ^ 2 * a / 2 := by positivity
  have hw : 0 < 1 / (2 * a) := by positivity
  refine ⟨chargeEnergy_lt_succ hJ hw.le m hq, ?_⟩
  refine (chargeEnergy_neg_ordering_iff hJ.le hw.le m).mpr
    (chargeEnergy_zero_lt_neg_one_of_lt hJ hw hm ?_) q hq
  have h1 : 3 * m * (g ^ 2 * a / 2) - 2 * (1 / (2 * a)) ^ 2 =
      (3 * m * g ^ 2 * a ^ 3 - 1) / (2 * a ^ 2) := by
    field_simp
  have h2 : 0 < (3 * m * g ^ 2 * a ^ 3 - 1) / (2 * a ^ 2) :=
    div_pos (by linarith) (by positivity)
  linarith

/-- **The conjecture of arXiv:2409.13510 holds at the parameters at which the source checks it**,
`m = g` and `a = 1 / g`, for every even number of sites; the source has `N = 10`. -/
theorem chargeEnergy_ordering_source {g : ℝ} (hg : 0 < g) {q : ℕ} (hq : q ≤ k) :
    chargeEnergy (2 * k + 1) (g ^ 2 * (1 / g) / 2) (1 / (2 * (1 / g))) g q <
        chargeEnergy (2 * k + 1) (g ^ 2 * (1 / g) / 2) (1 / (2 * (1 / g))) g (q + 1) ∧
      chargeEnergy (2 * k + 1) (g ^ 2 * (1 / g) / 2) (1 / (2 * (1 / g))) g (-q) <
        chargeEnergy (2 * k + 1) (g ^ 2 * (1 / g) / 2) (1 / (2 * (1 / g))) g (-q - 1) := by
  refine chargeEnergy_ordering hg.ne' (by positivity) hg ?_ hq
  have h1 : 3 * g * g ^ 2 * (1 / g) ^ 3 = 3 := by field_simp
  rw [h1]
  norm_num

end Schwinger

end LGT

end

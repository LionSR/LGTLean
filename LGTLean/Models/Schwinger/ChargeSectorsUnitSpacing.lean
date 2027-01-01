/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.ChargeSectorsPositiveMass
import LGTLean.Models.Schwinger.HeightCut

/-!
# The ordering of the charge sectors at the lattice spacing of the source

arXiv:2409.13510, `main.tex`, lines 375–379, conjectures for the lattice Schwinger model on an
open chain, at `μ = θ = 0`, that the lowest energy `E^{(q)}` of the sector of charge `q` increases
with `|q|`. The source uses the lattice spacing `a = 1 / g`, that is `J = w = g / 2`.

This file proves the conjecture for the Hamiltonian printed in the source, at this lattice
spacing, for every even number of sites and every mass `m ≥ 0`.

By `LGT.Schwinger.chargeEnergy_neg_ordering_iff` it remains to show `E^{(0)} < E^{(-1)}`. For
`3 m > 2 w` this is `LGT.Schwinger.chargeEnergy_zero_lt_neg_one_of_lt`. For smaller masses the
ground state of charge `-1` is mapped to states of charge `0` by one explicit map on the last three
sites (`LGT.HeightSystem.localMap`), whose entries are `0`, `1/4` and `1/2`. By
`LGT.WalkEnergy.add_le_energy_glued` the claim becomes one inequality between quadratic forms in
eight variables, which does not depend on the number of sites. It is linear in the mass, and is proved at
`m = 0` and `m = 7 w / 10` by sums of squares. The paper version, with another map, is
`docs/conjectures/charge_sector_ordering.md`, section 7.

**Scope restriction (the mass and the lattice spacing):** the source states the conjecture for
every mass and every lattice spacing. It is false for some negative masses
(`LGT.Schwinger.chargeEnergy_neg_one_lt_zero_ten_sites`). See
`docs/paper-gaps/schwinger_charge_sectors.tex`.

## Main results

* `LGT.HeightSystem.windowEnergy_add_le_neg_one` — `F_N(0, 0) + w / 50 ≤ F_N(0, -1)` for
  `J = w`, `0 ≤ m ≤ 7 w / 10` and even `N ≥ 4`.
* `LGT.Schwinger.chargeEnergy_ordering_unit_spacing` — the conjecture for `a = 1 / g` and
  `m ≥ 0`.
-/

open Finset

noncomputable section

namespace LGT

namespace HeightSystem

open WalkEnergy

variable {a : ℕ} {J w m : ℝ}

/-! ### The map -/

/-- The map from the right parts that end at `-1` to those that end at `0`. The right parts are
given by the steps of the last three sites. The map keeps the height at which they start. -/
def localMap : Bits → Bits → ℝ
  | (false, false, false), (false, false, true) => 1 / 2
  | (false, true, true), (false, false, true) => 1 / 4
  | (true, true, false), (false, false, true) => 1 / 4
  | (false, false, false), (true, false, false) => 1 / 4
  | (false, false, false), (true, true, true) => 1 / 2
  | (false, true, true), (true, true, true) => 1 / 4
  | (true, true, false), (true, true, true) => 1 / 4
  | (false, true, false), (false, true, true) => 1 / 4
  | (true, false, false), (true, false, true) => 1 / 2
  | (true, true, true), (true, false, true) => 1 / 4
  | _, _ => 0

/-- The rows that describe the part of a state that the map does not use. -/
def restRow : Bits ⊕ Fin 3 → Bits → ℝ
  | .inl t => fun i ↦ if i = t then 1 else 0
  | .inr 0 => fun i ↦ (if i = (false, false, true) then 1 else 0) -
      if i = (true, false, false) then 1 else 0
  | .inr 1 => fun i ↦ (if i = (false, false, true) then 1 else 0) -
      if i = (true, true, true) then 1 else 0
  | .inr 2 => fun i ↦ (if i = (true, false, false) then 1 else 0) -
      if i = (true, true, true) then 1 else 0

/-- Their weights. -/
def restWeight : Bits ⊕ Fin 3 → ℝ
  | .inl (false, false, true) => 1 / 8
  | .inl (false, true, true) => 15 / 16
  | .inl (true, false, false) => 11 / 16
  | .inl (true, false, true) => 11 / 16
  | .inl (true, true, true) => 1 / 8
  | .inl _ => 1
  | .inr 1 => 3 / 8
  | .inr _ => 1 / 8

/-- The heights at which they start. -/
def restHeight : Bits ⊕ Fin 3 → ℤ
  | .inl t => height₁ (-1) t
  | .inr _ => 0

theorem localMap_height (j i : Bits) (h : localMap j i ≠ 0) : height₁ (-1) i = height₁ 0 j := by
  revert h
  obtain ⟨j1, j2, j3⟩ := j
  obtain ⟨i1, i2, i3⟩ := i
  cases j1 <;> cases j2 <;> cases j3 <;> cases i1 <;> cases i2 <;> cases i3 <;>
    simp [localMap, height₁, height₂, height₃, bit]

theorem restRow_height (l : Bits ⊕ Fin 3) (i : Bits) (h : restRow l i ≠ 0) :
    height₁ (-1) i = restHeight l := by
  revert h
  obtain ⟨i1, i2, i3⟩ := i
  rcases l with t | l
  · intro h
    simp only [restRow, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    rw [restHeight, h]
  · fin_cases l <;> cases i1 <;> cases i2 <;> cases i3 <;>
      simp [restRow, restHeight, height₁, height₂, height₃, bit]

theorem restWeight_nonneg (l : Bits ⊕ Fin 3) : 0 ≤ restWeight l := by
  rcases l with ⟨t1, t2, t3⟩ | l
  · cases t1 <;> cases t2 <;> cases t3 <;> norm_num [restWeight]
  · fin_cases l <;> norm_num [restWeight]

/-- The rows and the map together preserve the norm. -/
theorem rest_add_localMap (v u : Bits → ℝ) :
    ∑ l, restWeight l * ((∑ i, restRow l i * v i) * ∑ i, restRow l i * u i) +
      ∑ j, (∑ i, localMap j i * v i) * (∑ i, localMap j i * u i) = ∑ i, v i * u i := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    restWeight, restRow, localMap, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    and_true, and_false, and_self, ite_true, ite_false, reduceCtorEq]
  ring

/-! ### The energies of the right parts -/

theorem endForm_neg_one (v : Bits → ℝ) :
    endForm (bitsEnergy J m (-1)) bitsHop w v =
      (J * 3 + m * 0) * v (false, false, false) ^ 2 +
      (J * 0 + m * 1) * v (false, false, true) ^ 2 +
      (J * 9 + m * 1) * v (false, true, false) ^ 2 +
      (J * 2 + m * 2) * v (false, true, true) ^ 2 +
      (J * 2 + m * 1) * v (true, false, false) ^ 2 +
      (J * 1 + m * 2) * v (true, false, true) ^ 2 +
      (J * 6 + m * 2) * v (true, true, false) ^ 2 +
      (J * 1 + m * 3) * v (true, true, true) ^ 2 -
      2 * w * (
        v (false, false, false) * v (false, true, true) +
        v (false, false, false) * v (true, false, false) +
        v (false, false, false) * v (true, true, false) +
        v (false, false, true) * v (true, false, true) +
        v (false, false, true) * v (true, true, true) +
        v (false, true, false) * v (true, true, false) +
        v (false, true, true) * v (true, true, true) +
        v (true, false, false) * v (true, true, true)) := by
  simp only [endForm, Fintype.sum_prod_type, Fintype.sum_bool, bitsEnergy, bitsHop, height₁, height₂,
    height₃, bit]
  norm_num
  ring

theorem endForm_zero (v : Bits → ℝ) :
    endForm (bitsEnergy J m 0) bitsHop w v =
      (J * 0 + m * 0) * v (false, false, false) ^ 2 +
      (J * 3 + m * 1) * v (false, false, true) ^ 2 +
      (J * 2 + m * 1) * v (false, true, false) ^ 2 +
      (J * 1 + m * 2) * v (false, true, true) ^ 2 +
      (J * 1 + m * 1) * v (true, false, false) ^ 2 +
      (J * 6 + m * 2) * v (true, false, true) ^ 2 +
      (J * 1 + m * 2) * v (true, true, false) ^ 2 +
      (J * 2 + m * 3) * v (true, true, true) ^ 2 -
      2 * w * (
        v (false, false, false) * v (false, true, true) +
        v (false, false, false) * v (true, false, false) +
        v (false, false, false) * v (true, true, false) +
        v (false, false, true) * v (true, false, true) +
        v (false, false, true) * v (true, true, true) +
        v (false, true, false) * v (true, true, false) +
        v (false, true, true) * v (true, true, true) +
        v (true, false, false) * v (true, true, true)) := by
  simp only [endForm, Fintype.sum_prod_type, Fintype.sum_bool, bitsEnergy, bitsHop, height₁, height₂,
    height₃, bit]
  norm_num
  ring

/-! ### The bounds for the cores -/

/-- The lower bound of the energy of a core that ends at `z`, relative to the energy of the
neutral chain. -/
def coreBound (J w m : ℝ) (z : ℤ) : ℝ :=
  3 / 2 * ((4 * w - J - 2 * m) / 5) + J / 2 * if z ≤ 0 then (z : ℝ) ^ 2 else ((z : ℝ) - 1) ^ 2 - 1

/-- The energy gained by a pair is at least the one of the trial state with amplitudes `2, 1`. -/
theorem le_pairGain (h : ℝ) (hw : 0 < w) : (4 * w - h) / 5 ≤ pairGain h w := by
  have h1 := pairGain_pos h hw
  have h2 := pairGain_eq h w
  set e := pairGain h w
  have h3 : 0 ≤ e * (5 * e - (4 * w - h)) := by nlinarith [sq_nonneg (2 * e - w)]
  have h4 := nonneg_of_mul_nonneg_right h3 h1
  linarith

theorem add_coreBound_le (hJ : 0 ≤ J) (hw : 0 < w) (m : ℝ) (z : ℤ)
    (hz : Nonempty (Win (a + 1) (2 * a + 1) 0 z)) :
    windowEnergy (a + 1) (2 * (a + 1) + 2) J w m 0 0 + coreBound J w m z ≤
      windowEnergy (a + 1) (2 * a + 1) J w m 0 z := by
  have g := le_pairGain (J + 2 * m) hw
  have h1 := windowEnergy_add_pairGain_le (k := a + 1) (le_refl (a + 1)) hw J m
  have h2 := windowEnergy_add_pairGain_le (k := a + 1) (Nat.le_succ a) hw J m
  have h3 : 2 * (a + 1) = 2 * a + 2 := by ring
  rw [h3] at h1 ⊢
  rw [coreBound]
  split_ifs with hs
  · have h4 := windowEnergy_odd_nonpos (k := a + 1) (Nat.le_succ a) hs hz hJ hw.le m
    linarith
  · have h4 := windowEnergy_odd_pos (k := a + 1) (Nat.le_succ a) (by omega) hz hJ hw.le m
    linarith

/-! ### The inequality in eight variables -/

theorem quadratic_zero (v0 v1 v2 v3 v4 v5 v6 v7 : ℝ) :
    0 ≤
      219 / 50 * (v0 - 50 / 219 * v3 - 50 / 219 * v4 - 50 / 219 * v6) ^ 2 +
      367 / 400 * (v1 + 25 / 367 * v3 + 5 / 367 * v4 - 275 / 367 * v5 - 385 / 367 * v7) ^ 2 +
      297 / 25 * (v2 - 25 / 297 * v6) ^ 2 +
      23588929 / 8037300 * (v3 - 7367375 / 94355716 * v4 + 1505625 / 94355716 * v5 - 1835000 /
        23588929 * v6 - 7008000 / 23588929 * v7) ^ 2 +
      97276064397 / 37742286400 * (v4 + 5209311175 / 97276064397 * v5 - 9289780000 / 97276064397 *
        v6 - 39345137920 / 97276064397 * v7) ^ 2 +
      47214270843013 / 77820851517600 * (v5 + 1309275500000 / 47214270843013 * v6 - 26379703288000
        / 47214270843013 * v7) ^ 2 +
      4925999715406259959 / 701131922018743050 * (v6 - 110767043019600000 / 4925999715406259959 *
        v7) ^ 2 +
      4206417150015082433 / 123149992885156498975 * (v7) ^ 2 := by
  positivity

theorem quadratic_seven_tenths (v0 v1 v2 v3 v4 v5 v6 v7 : ℝ) :
    0 ≤
      99 / 25 * (v0 - 25 / 99 * v3 - 25 / 99 * v4 - 25 / 99 * v6) ^ 2 +
      59 / 50 * (v1 + 25 / 472 * v3 + 13 / 236 * v4 - 275 / 472 * v5 - 49 / 59 * v7) ^ 2 +
      304 / 25 * (v2 - 25 / 304 * v6) ^ 2 +
      72412781 / 18691200 * (v3 - 4784350 / 72412781 * v4 + 680625 / 72412781 * v5 - 4720000 /
        72412781 * v6 - 871200 / 3811199 * v7) ^ 2 +
      20688203341 / 7241278100 * (v4 + 2393628625 / 41376406682 * v5 - 1949422500 / 20688203341 *
        v6 - 6803387532 / 20688203341 * v7) ^ 2 +
      12616000065309 / 8275281336400 * (v5 + 148519375000 / 12616000065309 * v6 - 1620290719400 /
        12616000065309 * v7) ^ 2 +
      765441923538364499 / 95881600496348400 * (v6 - 13802172362080000 / 765441923538364499 * v7)
        ^ 2 +
      42615113947245923616 / 19136048088459112475 * (v7) ^ 2 := by
  positivity

/-- The quadratic form that is left on the last three sites is at least `w / 50`. -/
theorem quadratic_bound (hw : 0 < w) (hm : 0 ≤ m) (hmw : m ≤ 7 / 10 * w) (v : Bits → ℝ) :
    w / 50 * ∑ i, v i ^ 2 ≤ endForm (bitsEnergy w m (-1)) bitsHop w v -
      endForm (bitsEnergy w m 0) bitsHop w (fun j ↦ ∑ i, localMap j i * v i) +
        ∑ l, restWeight l * (coreBound w w m (restHeight l) * (∑ i, restRow l i * v i) ^ 2) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hmw) (quadratic_zero (v (false, false, false))
    (v (false, false, true)) (v (false, true, false)) (v (false, true, true))
    (v (true, false, false)) (v (true, false, true)) (v (true, true, false)) (v (true, true, true)))
  have h2 := mul_nonneg hm (quadratic_seven_tenths (v (false, false, false))
    (v (false, false, true)) (v (false, true, false)) (v (false, true, true))
    (v (true, false, false)) (v (true, false, true)) (v (true, true, false)) (v (true, true, true)))
  rw [endForm_neg_one, endForm_zero, ← sub_nonneg]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    restWeight, restRow, localMap, restHeight, coreBound, height₁, height₂, height₃, bit,
    Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    and_true, and_false, and_self, ite_true, ite_false, reduceCtorEq]
  norm_num
  linear_combination 10 / 7 * h1 + 10 / 7 * h2

/-- **`F_N(0, 0) + w / 50 ≤ F_N(0, -1)`** for `J = w`, `0 ≤ m ≤ 7 w / 10` and `N = 2 a + 4`. -/
theorem windowEnergy_add_le_neg_one (hw : 0 < w) (hm : 0 ≤ m) (hmw : m ≤ 7 / 10 * w) :
    windowEnergy (a + 1) (2 * (a + 1) + 2) w w m 0 0 + w / 50 ≤
      windowEnergy (a + 1) (2 * (a + 1) + 2) w w m 0 (-1) := by
  have hne : Nonempty {p : Core a × Bits // Fit p.1 (height₁ (-1) p.2)} :=
    (Equiv.ofBijective _ (joinConf_bijective (a := a) (-1))).nonempty_congr.mpr
      (nonempty_window (by omega))
  rw [← gluedSystem_energy, ← gluedSystem_energy]
  refine add_le_energy_glued localMap localMap_height restHeight restWeight restWeight_nonneg
    restRow restRow_height rest_add_localMap le_rfl (fun l ↦ coreBound w w m (restHeight l))
    (fun l hl ↦ ?_) (quadratic_bound hw hm hmw)
  rw [gluedSystem_energy, coreSystem_energy]
  exact add_coreBound_le hw.le hw m _ ((coreEquiv a _).nonempty_congr.mp hl)

end HeightSystem

namespace Schwinger

open HeightSystem WalkEnergy

variable {k : ℕ}

/-- `E^{(0)} < E^{(-1)}` for `J = w`, every even number of sites and every `m ≥ 0`. -/
theorem chargeEnergy_zero_lt_neg_one_of_eq {w m : ℝ} (hw : 0 < w) (hm : 0 ≤ m) :
    chargeEnergy (2 * k + 1) w w m 0 < chargeEnergy (2 * k + 1) w w m (-1) := by
  rcases le_or_gt m (7 / 10 * w) with h | h
  · rcases k with _ | a
    · exact (chargeEnergy_zero_lt_neg_one_iff hw.le hw).mpr (by positivity)
    · have h1 := windowEnergy_add_le_neg_one (a := a) hw hm h
      rw [chargeEnergy_eq _ _ _ _ (by rw [abs_le]; push_cast; omega),
        chargeEnergy_eq _ _ _ _ (by rw [abs_le]; push_cast; omega)]
      refine sub_lt_sub_right (lt_of_lt_of_le ?_ h1) _
      exact lt_add_of_pos_right _ (by positivity)
  · exact chargeEnergy_zero_lt_neg_one_of_lt hw hw (by nlinarith) (by nlinarith)

/-- **The conjecture of arXiv:2409.13510, lines 375–379, at the lattice spacing `a = 1 / g` of the
source, for the Hamiltonian printed there**: for every even number `N = 2 k + 2` of sites and every
mass `m ≥ 0`, the lowest energies of the charge sectors satisfy `E^{(q)} < E^{(q+1)}` and
`E^{(-q)} < E^{(-q-1)}` for `0 ≤ q < N / 2`. -/
theorem chargeEnergy_ordering_unit_spacing {g m : ℝ} (hg : 0 < g) (hm : 0 ≤ m) {q : ℕ}
    (hq : q ≤ k) :
    chargeEnergy (2 * k + 1) (g ^ 2 * (1 / g) / 2) (1 / (2 * (1 / g))) m q <
        chargeEnergy (2 * k + 1) (g ^ 2 * (1 / g) / 2) (1 / (2 * (1 / g))) m (q + 1) ∧
      chargeEnergy (2 * k + 1) (g ^ 2 * (1 / g) / 2) (1 / (2 * (1 / g))) m (-q) <
        chargeEnergy (2 * k + 1) (g ^ 2 * (1 / g) / 2) (1 / (2 * (1 / g))) m (-q - 1) := by
  have h1 : g ^ 2 * (1 / g) / 2 = g / 2 := by field_simp
  have h2 : 1 / (2 * (1 / g)) = g / 2 := by field_simp
  rw [h1, h2]
  have hw : 0 < g / 2 := by positivity
  exact ⟨chargeEnergy_lt_succ hw hw.le m hq, (chargeEnergy_neg_ordering_iff hw.le hw.le m).mpr
    (chargeEnergy_zero_lt_neg_one_of_eq hw hm) q hq⟩

end Schwinger

end LGT

end

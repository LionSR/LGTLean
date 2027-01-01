/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Elementary definitions that unrelated parts of the library share

Signs of a Boolean (`LGT.intSign`, `LGT.complexSign`, `LGT.oddSign`) and of a unit of `ℤ`
(`LGT.unitSign`), flips of one bit of a configuration or of an orientation (`LGT.flipAt`,
`LGT.flipDir`), positions counted from either end (`LGT.revIndex`), the checkerboard colouring of
a torus (`LGT.checkerboard`), the sites and unit steps of a cubic torus (`LGT.TorusSite`,
`LGT.torusUnit`), integer vectors as complex vectors (`ManyBody.GaussianSum.intVec`), a few facts
on residues and `tanh`, and `2 ≠ 0` for real power series (`ManyBody.two_ne_zero_powerSeries`).

This file mentions no gauge theory and belongs in QICLean.
-/

namespace LGT

/-! ### Signs of a Boolean -/

/-- The integer sign `±1` of a Boolean, `+1` for `true`. -/
def intSign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem intSign_not (b : Bool) : intSign (!b) = -intSign b := by cases b <;> rfl

theorem intSign_le_one (b : Bool) : intSign b ≤ 1 := by cases b <;> decide

/-- The complex sign `±1` of a Boolean, `+1` for `true`. -/
def complexSign (b : Bool) : ℂ := if b then 1 else -1

@[simp] theorem complexSign_not (b : Bool) : complexSign (!b) = -complexSign b := by
  cases b <;> simp [complexSign]

/-- The real sign `(-1)^b` of a bit `b`, `-1` for `true`. -/
def oddSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem oddSign_false : oddSign false = 1 := rfl

@[simp] theorem oddSign_true : oddSign true = -1 := rfl

theorem oddSign_xor (b c : Bool) : oddSign (b ^^ c) = oddSign b * oddSign c := by
  cases b <;> cases c <;> simp

@[simp] theorem oddSign_not (b : Bool) : oddSign (!b) = -oddSign b := by cases b <;> simp

theorem oddSign_mul_self (b : Bool) : oddSign b * oddSign b = 1 := by
  cases b <;> simp

/-! ### The sign of a unit of `ℤ` -/

/-- The complex number `±1` of an element of `ℤˣ`. -/
abbrev unitSign (s : ℤˣ) : ℂ := ((s : ℤ) : ℂ)

theorem unitSign_one : unitSign 1 = 1 := by simp [unitSign]

theorem unitSign_neg_one : unitSign (-1) = -1 := by simp [unitSign]

theorem unitSign_mul (s t : ℤˣ) : unitSign (s * t) = unitSign s * unitSign t := by
  simp [unitSign]

theorem unitSign_mul_self (s : ℤˣ) : unitSign s * unitSign s = 1 := by
  rw [← unitSign_mul, Int.units_mul_self, unitSign_one]

theorem unitSign_inv (s : ℤˣ) : unitSign s⁻¹ = unitSign s := by rw [Int.units_inv_eq_self]

/-! ### Flips -/

section FlipAt

variable {ι : Type*} [DecidableEq ι]

/-- The configuration of bits with the bit at `i` flipped. -/
def flipAt (i : ι) (e : ι → Bool) : ι → Bool := Function.update e i (!e i)

theorem flipAt_same (i : ι) (e : ι → Bool) : flipAt i e i = !e i := by
  simp [flipAt]

theorem flipAt_ne {i j : ι} (h : j ≠ i) (e : ι → Bool) : flipAt i e j = e j := by
  simp [flipAt, h]

theorem flipAt_flipAt (i : ι) (e : ι → Bool) : flipAt i (flipAt i e) = e := by
  simp [flipAt]

theorem flipAt_comm (i j : ι) (e : ι → Bool) : flipAt i (flipAt j e) = flipAt j (flipAt i e) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  funext k
  rcases eq_or_ne k i with rfl | hi
  · rw [flipAt_same, flipAt_ne h, flipAt_ne h, flipAt_same]
  rcases eq_or_ne k j with rfl | hj
  · rw [flipAt_ne hi, flipAt_same, flipAt_same, flipAt_ne hi]
  rw [flipAt_ne hi, flipAt_ne hj, flipAt_ne hj, flipAt_ne hi]

end FlipAt

/-- Reversal of an oriented object: it acts on the orientation only. -/
def flipDir {α : Type*} (d : α × Bool) : α × Bool := (d.1, !d.2)

@[simp] theorem flipDir_flipDir {α : Type*} (d : α × Bool) : flipDir (flipDir d) = d := by
  simp [flipDir]

@[simp] theorem flipDir_ne {α : Type*} (d : α × Bool) : flipDir d ≠ d := fun h ↦
  Bool.not_ne_self d.2 (congrArg Prod.snd h)

/-- The position `k` of a chain `0, …, n`, counted from the far end if `rev` holds. -/
def revIndex (rev : Bool) (n k : ℕ) : ℕ := if rev then n - k else k

/-! ### The torus -/

/-- The sites of the periodic cubic lattice of side `L` in `d` dimensions. -/
abbrev TorusSite (d L : ℕ) : Type := Fin d → ZMod L

/-- The unit step of the torus in the direction `i`. -/
def torusUnit {d L : ℕ} (i : Fin d) : TorusSite d L := Pi.single i 1

/-- **The checkerboard colouring** of the two-dimensional torus: the parity of the sum of the
coordinates. -/
def checkerboard {M N : ℕ} (r : ZMod M × ZMod N) : ZMod 2 :=
  ZMod.cast r.1 + ZMod.cast r.2

section Even

variable {M N : ℕ} [hM : Fact (2 ∣ M)] [hN : Fact (2 ∣ N)]

omit hN in
theorem checkerboard_add_one_left (x : ZMod M) (y : ZMod N) :
    checkerboard (x + 1, y) = checkerboard (x, y) + 1 := by
  simp only [checkerboard, ZMod.cast_add hM.out, ZMod.cast_one hM.out]
  ring

omit hM in
theorem checkerboard_add_one_right (x : ZMod M) (y : ZMod N) :
    checkerboard (x, y + 1) = checkerboard (x, y) + 1 := by
  simp only [checkerboard, ZMod.cast_add hN.out, ZMod.cast_one hN.out]
  ring

omit hN in
theorem checkerboard_sub_one_left (x : ZMod M) (y : ZMod N) :
    checkerboard (x - 1, y) = checkerboard (x, y) + 1 := by
  have h := checkerboard_add_one_left (x - 1) y
  rw [sub_add_cancel] at h
  rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit hM in
theorem checkerboard_sub_one_right (x : ZMod M) (y : ZMod N) :
    checkerboard (x, y - 1) = checkerboard (x, y) + 1 := by
  have h := checkerboard_add_one_right x (y - 1)
  rw [sub_add_cancel] at h
  rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Even

/-! ### Residues and `tanh` -/

theorem natAbs_valMinAbs_intCast_le {L : ℕ} [NeZero L] (a : ℤ) :
    ((a : ZMod L)).valMinAbs.natAbs ≤ a.natAbs :=
  ZMod.natAbs_min_of_le_div_two L _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)

theorem two_ne_zero_of_three_le {k : ℕ} (hk : 3 ≤ k) : (2 : ZMod k) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 k).1 (by simpa using h)
  have := Nat.le_of_dvd two_pos this
  omega

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos _).le

end LGT

namespace ManyBody.GaussianSum

/-- An integer vector as a complex vector. -/
def intVec {ι : Type*} (n : ι → ℤ) : ι → ℂ := fun i ↦ n i

end ManyBody.GaussianSum

namespace ManyBody

open PowerSeries in
theorem two_ne_zero_powerSeries : (2 : PowerSeries ℝ) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  norm_num at this

end ManyBody

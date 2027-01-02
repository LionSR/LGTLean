/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Rounding
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp

/-!
# Nonnegative ratios without reducing fractions

Use cross products at the seed and one integer quotient per
step. A vanishing denominator has the same interpretation as
in Lean's division on the reals. The actual interior ratios
have both entries positive.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

/-- Just two machine-independent natural numbers. -/
structure Fraction where
  num : ℕ
  den : ℕ
deriving Inhabited

namespace Fraction

variable (a b : Fraction)

noncomputable def value := (a.num : ℝ) / a.den

def greater :=
  if a.den = 0 then b else if b.den = 0 then a else
    if a.num * b.den ≤ b.num * a.den then b else a

def seed (S : ℕ) := (⟨S * a.den, a.num⟩ : Fraction)

def whole := a.num / a.den

def advance := (⟨a.num * b.num / (a.den * b.den), 1⟩ : Fraction)

theorem value_nn : 0 ≤ a.value := by unfold value; positivity

theorem greater_value : (a.greater b).value = max a.value b.value := by
  rw [greater]
  split
  next h => rw [max_eq_right (by simpa [value, h] using b.value_nn)]
  split
  next h => rw [max_eq_left (by simpa [value, h] using a.value_nn)]
  next ha hb =>
    have hh : a.value ≤ b.value ↔ a.num * b.den ≤ b.num * a.den := by
      rw [value, value, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast Iff.rfl
    split
    next h => exact (max_eq_right (hh.mpr h)).symm
    next h => exact (max_eq_left (le_of_not_ge (mt hh.mp h))).symm

theorem seed_value (S : ℕ) : (a.seed S).value = S / a.value := by
  rw [seed, value, value, div_div_eq_mul_div]
  simp

theorem whole_value : a.whole = ⌊a.value⌋₊ :=
  (Nat.floor_div_eq_div _ _).symm

theorem advance_value : (a.advance b).value = ⌊a.value * b.value⌋₊ := by
  rw [value, value, value, div_mul_div_comm]
  simp only [advance, Nat.cast_one, div_one]
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.floor_div_eq_div]

def discount (k v u : ℕ) : Fraction := ⟨(7 ^ (k + 1) - 1) * v, 7 ^ (k + 1) * u⟩

theorem discount_value (k v u : ℕ) :
    (discount k v u).value = (1 - (1 / 7 : ℝ) ^ (k + 1)) * v / u := by
  have hp : 1 ≤ 7 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  simp only [value, discount, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat, one_div, inv_pow]
  rw [div_mul_eq_div_div, mul_div_right_comm, sub_div, div_self (by positivity), one_div]

end Fraction

end ManyBody.FourTerm

end

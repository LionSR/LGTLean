/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A nonlinear nearest-neighbour equation for ratios

Let `a i`, `b i`, `0 ≤ i ≤ n`, be numbers in `[0, 1/16]` with `a 0 = b n = 0` (an `Interaction n`).
This file considers positive sequences `x` with

  `x i = (1 + a i / x (i-1)) / (1 + b i * x (i+1))`,  `0 ≤ i ≤ n`.

Ratios of consecutive coordinates of a positive solution of a four-term linear recurrence satisfy
an equation of this form after normalization. The right-hand side is `update x i`; iterating it
from the constant sequence one gives `iterate k`.

The set of sequences with `x i ≤ 16/15` and `1 / x i ≤ 16/15` (`Balanced n x`) is preserved by the
update, and it contains every positive solution. The bounds do not depend on `n`.

## Main definitions

* `ManyBody.FourTerm.Interaction`: the coefficients `a`, `b`.
* `ManyBody.FourTerm.Interaction.update`, `ManyBody.FourTerm.Interaction.iterate`: the map and its
  iterates.
* `ManyBody.FourTerm.Interaction.Solves`: positive solutions.

## Main results

* `ManyBody.FourTerm.Interaction.iterate_balanced`: bounds on the iterates.
* `ManyBody.FourTerm.Interaction.Solves.balanced`: bounds on every positive solution.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

/-- Coefficients `a i` and `b i` in `[0, 1/16]` on the sites `0, …, n`, with `a 0 = 0` and
`b n = 0`. -/
structure Interaction (n : ℕ) where
  /-- The coefficient of the reciprocal at the preceding site. -/
  a : ℕ → ℝ
  /-- The coefficient of the value at the following site. -/
  b : ℕ → ℝ
  /-- Site `0` has no preceding site. -/
  left : a 0 = 0
  /-- Site `n` has no following site. -/
  right : b n = 0
  /-- The coefficients `a i` lie in `[0, 1/16]`. -/
  prev : ∀ i, i ≤ n → 0 ≤ a i ∧ 16 * a i ≤ 1
  /-- The coefficients `b i` lie in `[0, 1/16]`. -/
  next : ∀ i, i ≤ n → 0 ≤ b i ∧ 16 * b i ≤ 1

/-- The numbers `x i`, `i ≤ n`, are positive, and both `x i` and its reciprocal are at most
`16/15`. -/
def Balanced (n : ℕ) (x : ℕ → ℝ) :=
  ∀ i, i ≤ n → 0 < x i ∧ x i ≤ 16 / 15 ∧ (x i)⁻¹ ≤ 16 / 15

namespace Interaction

variable {n : ℕ} (A : Interaction n) {x : ℕ → ℝ}

/-- The function `(1 + a x) / (1 + b y)`. -/
def fraction (a b x y : ℝ) := (1 + a * x) / (1 + b * y)

/-- The right-hand side `(1 + a i / x (i-1)) / (1 + b i * x (i+1))` of the equation. At `i = n` the
index `i + 1` is replaced by `n`, which has no effect since `b n = 0`. -/
def update (x : ℕ → ℝ) (i : ℕ) :=
  fraction (A.a i) (A.b i) (x (i - 1))⁻¹ (x (min (i + 1) n))

/-- The iterates of `update`, starting from the constant sequence one. -/
def iterate : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => A.update (iterate k)

/-- `x` is positive on `0, …, n` and is a fixed point of `update` there. -/
structure Solves (x : ℕ → ℝ) : Prop where
  /-- The solution is positive. -/
  pos : ∀ i, i ≤ n → 0 < x i
  /-- The equation at each site. -/
  eq : ∀ i, i ≤ n → x i = A.update x i

variable {a b u v : ℝ}

/-- Taking the reciprocal of `(1 + a u) / (1 + b v)` exchanges the two terms. -/
theorem flip_fraction (a b u v : ℝ) : (fraction a b u v)⁻¹ = fraction b a v u :=
  inv_div _ _

theorem fraction_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) (hv : 0 < v) :
    0 < fraction a b u v := by unfold fraction; positivity

/-- If `0 ≤ a ≤ 1/16`, `b ≥ 0` and `u, v > 0`, then `(1 + a u) / (1 + b v) ≤ 1 + u / 16`. -/
theorem fraction_le (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 16 * a ≤ 1)
    (hu : 0 < u) (hv : 0 < v) : fraction a b u v ≤ 1 + u / 16 := by
  refine (div_le_self (by positivity : 0 ≤ 1 + a * u)
    (le_add_of_nonneg_right (mul_nonneg hb hv.le))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ha' hu.le]

/-- The update preserves the bounds `x i ≤ 16/15` and `1 / x i ≤ 16/15`. -/
theorem update_balanced (h : Balanced n x) : Balanced n (A.update x) := by
  intro i hi
  obtain ⟨hu, _, hu'⟩ := h (i - 1) (by omega)
  obtain ⟨hv, hv', _⟩ := h (min (i + 1) n) (min_le_right _ _)
  obtain ⟨ha, ha'⟩ := A.prev i hi
  obtain ⟨hb, hb'⟩ := A.next i hi
  have hw := inv_pos.mpr hu
  rw [update, flip_fraction]
  exact ⟨fraction_pos ha hb hw hv,
    (fraction_le ha hb ha' hw hv).trans (by linarith only [hu']),
    (fraction_le hb ha hb' hv hw).trans (by linarith only [hv'])⟩

/-- All iterates satisfy the bounds `x i ≤ 16/15` and `1 / x i ≤ 16/15`. -/
theorem iterate_balanced (k : ℕ) : Balanced n (A.iterate k) := by
  induction k with
  | zero => intro i hi; norm_num [iterate]
  | succ k h => exact A.update_balanced h

variable {A}

/-- A solution satisfies `x i ≤ 1 + 1 / (16 x (i-1))` and `1 / x i ≤ 1 + x (i+1) / 16`. -/
theorem Solves.upper (h : A.Solves x) {i : ℕ} (hi : i ≤ n) :
    x i ≤ 1 + (x (i - 1))⁻¹ / 16 ∧ (x i)⁻¹ ≤ 1 + x (min (i + 1) n) / 16 := by
  obtain ⟨ha, ha'⟩ := A.prev i hi
  obtain ⟨hb, hb'⟩ := A.next i hi
  have hu := inv_pos.mpr (h.pos (i - 1) (by omega))
  have hv := h.pos (min (i + 1) n) (min_le_right _ _)
  have he := h.eq i hi
  exact ⟨he.le.trans (fraction_le ha hb ha' hu hv), by
    nth_rw 1 [he, update, flip_fraction]
    exact fraction_le hb ha hb' hv hu⟩

/-- Every positive solution satisfies `x i ≤ 16/15` and `1 / x i ≤ 16/15`, independently of `n`. -/
theorem Solves.balanced (h : A.Solves x) : Balanced n x := by
  intro i hi
  obtain ⟨hp, hq⟩ := h.upper hi
  refine ⟨h.pos _ hi, ?_, ?_⟩
  · by_cases he : i = 0
    · subst i
      rw [h.eq 0 hi, update, fraction, A.left, zero_mul, add_zero]
      have hz := mul_nonneg (A.next 0 hi).1 (h.pos _ (min_le_right (0 + 1) n)).le
      exact (div_le_self zero_le_one (le_add_of_nonneg_right hz)).trans (by norm_num)
    have hn := (h.upper (show i - 1 ≤ n by omega)).2
    rw [show min (i - 1 + 1) n = i by omega] at hn
    linarith only [hn, hp]
  · by_cases he : i = n
    · subst i
      rw [h.eq n hi, update, flip_fraction, fraction, A.right, zero_mul, add_zero]
      have hz := mul_nonneg (A.prev n hi).1
        (inv_nonneg.mpr (h.pos (n - 1) (by omega)).le)
      exact (div_le_self zero_le_one (le_add_of_nonneg_right hz)).trans (by norm_num)
    have hn := (h.upper (show i + 1 ≤ n by omega)).1
    rw [Nat.add_sub_cancel] at hn
    rw [min_eq_left (show i + 1 ≤ n by omega)] at hq
    linarith only [hn, hq]

end Interaction

end ManyBody.FourTerm

end

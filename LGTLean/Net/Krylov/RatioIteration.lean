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
# A uniform iteration for adjacent ratios

In balanced coordinates the four-term equation has only two
small coefficients at each site. The update uses the reciprocal
at the preceding site and the value at the next one. We bound
both the value and its reciprocal by 16/15.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

/-- Local weights in the balanced ratio equation on `0,...,n`. -/
structure Interaction (n : ℕ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  left : a 0 = 0
  right : b n = 0
  prev : ∀ i, i ≤ n → 0 ≤ a i ∧ 16 * a i ≤ 1
  next : ∀ i, i ≤ n → 0 ≤ b i ∧ 16 * b i ≤ 1

/-- Both orientations of a ratio lie in the invariant interval. -/
def Balanced (n : ℕ) (x : ℕ → ℝ) :=
  ∀ i, i ≤ n → 0 < x i ∧ x i ≤ 16 / 15 ∧ (x i)⁻¹ ≤ 16 / 15

namespace Interaction

variable {n : ℕ} (A : Interaction n) {x : ℕ → ℝ}

def fraction (a b x y : ℝ) := (1 + a * x) / (1 + b * y)

/-- The clamp at the final site is immaterial since `b n = 0`. -/
def update (x : ℕ → ℝ) (i : ℕ) :=
  fraction (A.a i) (A.b i) (x (i - 1))⁻¹ (x (min (i + 1) n))

/-- The initial value and the parallel nearest-neighbour updates. -/
def iterate : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => A.update (iterate k)

structure Solves (x : ℕ → ℝ) : Prop where
  pos : ∀ i, i ≤ n → 0 < x i
  eq : ∀ i, i ≤ n → x i = A.update x i

variable {a b u v : ℝ}

theorem flip_fraction (a b u v : ℝ) : (fraction a b u v)⁻¹ = fraction b a v u :=
  inv_div _ _

theorem fraction_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) (hv : 0 < v) :
    0 < fraction a b u v := by unfold fraction; positivity

theorem fraction_le (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 16 * a ≤ 1)
    (hu : 0 < u) (hv : 0 < v) : fraction a b u v ≤ 1 + u / 16 := by
  refine (div_le_self (by positivity : 0 ≤ 1 + a * u)
    (le_add_of_nonneg_right (mul_nonneg hb hv.le))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ha' hu.le]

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

theorem iterate_balanced (k : ℕ) : Balanced n (A.iterate k) := by
  induction k with
  | zero => intro i hi; norm_num [iterate]
  | succ k h => exact A.update_balanced h

variable {A}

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

/-- Each estimate feeds directly into the reciprocal estimate
one step away. There is no dependence on the length. -/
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

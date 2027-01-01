/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two coupled pentadiagonal equations

Write the off-diagonal entries in a row as `-d, -(c-d), -(a-b), -b`, in order
of displacements `-2, -1, 1, 2`. Write `s` for the row sum. In first differences
the equation `P x = -μ y` takes the form

`a (x₊ - x) + b (x₊₊ - x₊) = c (x - x₋) + d (x₋ - x₋₋) + s x + μ y`.

The second equation exchanges the two sequences and uses the other set of rows.
We deform the coefficient of the second forward difference only.

These are sufficient conditions for a matrix result motivated by the seventh Casimir
problem in arXiv:2407.19181v2, lines 883–885. They make no assertion about the
coefficients of the Fock-space operator.
-/

namespace ManyBody.Pentadiagonal

/-- Coefficients of one row in the equation for the first differences. -/
structure Row where
  /-- Sum of the two forward rates. -/
  a : ℝ
  /-- Rate of the forward step of length two. -/
  b : ℝ
  /-- Sum of the two backward rates. -/
  c : ℝ
  /-- Rate of the backward step of length two. -/
  d : ℝ
  /-- Row sum of the signed matrix. -/
  s : ℝ

/-- Diagonal entry in the ordinary coordinates. -/
def Row.diag (r : Row) : ℝ := r.a + r.c + r.s

/-- The state at a negative index is zero. Coefficients at `-1` can be any nonnegative
continuations satisfying the tests below. -/
abbrev Rows := ℤ → Row

/-- Sign and endpoint conditions on the rows indexed by `0,…,n`. -/
structure IsRegular (n : ℕ) (X : Rows) : Prop where
  /-- The total forward rate is nonnegative, including at the extra index. -/
  a : ∀ i : ℤ, -1 ≤ i → i ≤ n → 0 ≤ (X i).a
  /-- The second forward rate is nonnegative. -/
  b : ∀ i : ℤ, -1 ≤ i → i ≤ n → 0 ≤ (X i).b
  /-- The nearest forward rate is positive up to the last row. -/
  forward : ∀ i : ℤ, 0 ≤ i → i < n → (X i).b < (X i).a
  /-- The two-step forward rate is small compared with the next nearest step. -/
  small : ∀ i : ℤ, 1 ≤ i → i < n → 4 * (X (i - 1)).b ≤ (X i).a - (X i).b
  /-- The second backward rate is nonnegative. -/
  d : ∀ i : ℤ, 0 ≤ i → i ≤ n → 0 ≤ (X i).d
  /-- The nearest backward step dominates the other one. -/
  backward : ∀ i : ℤ, 0 ≤ i → i ≤ n → 2 * (X i).d ≤ (X i).c
  /-- The row sums are positive. -/
  s : ∀ i : ℤ, 0 ≤ i → i ≤ n → 0 < (X i).s
  /-- No backward steps from the first row. -/
  start : (X 0).c = 0
  /-- No backward step of length two from row one. -/
  second : (X 1).d = 0
  /-- No forward step of length two from the penultimate row. -/
  penult : (X (n - 1 : ℤ)).b = 0
  /-- No forward steps from the last row. -/
  last : (X n).a = 0 ∧ (X n).b = 0

namespace IsRegular

variable {n : ℕ} {X : Rows} (h : IsRegular n X) {i : ℤ}
include h

theorem c (hi : 0 ≤ i) (hin : i ≤ n) : 0 ≤ (X i).c := by
  linarith only [h.d i hi hin, h.backward i hi hin]

theorem diag (hi : 0 ≤ i) (hin : i ≤ n) : 0 < (X i).diag := by
  unfold Row.diag
  exact add_pos_of_nonneg_of_pos (add_nonneg (h.a i (by omega) hin) (h.c hi hin)) (h.s i hi hin)

theorem a_pos (hi : 0 ≤ i) (hin : i < n) : 0 < (X i).a :=
  lt_of_le_of_lt (h.b i (by omega) hin.le) (h.forward i hi hin)

theorem d_zero : (X 0).d = 0 := by
  linarith only [h.d 0 le_rfl (by omega), h.backward 0 le_rfl (by omega), h.start]

end IsRegular

/-- First backward difference. -/
def diff (x : ℤ → ℝ) (i : ℤ) := x i - x (i - 1)

/-- The equation in row `i`. At `θ = 1` this is the original difference equation. -/
def Holds (X : Rows) (μ θ : ℝ) (x y : ℤ → ℝ) (i : ℤ) : Prop :=
  (X i).a * diff x (i + 1) + θ * (X i).b * diff x (i + 2) =
    (X i).c * diff x i + (X i).d * diff x (i - 1) + (X i).s * x i + μ * y i

namespace Test

variable (X Y : Rows) (i : ℤ)

/-- A bound for the contribution from the past in the companion equation. -/
def u (Y : Rows) (i : ℤ) := (Y i).s + 2 * (Y i).c

/-- The difference of the two coefficients reaching the same future site. -/
def h (X : Rows) (i : ℤ) := (X (i + 1)).a - (X i).b

/-- The determinant in the elimination of the two forward steps. -/
def K := h X i * (Y i).a - (X i).b * u Y i

/-- The contribution of the two row sums in the first sequence. -/
def N (X : Rows) (i : ℤ) := (X (i + 1)).a * (X i).s - (X i).b * (X (i + 1)).s

/-- Coefficient of the square of the coupling after including the preceding row. -/
def T := (X i).b * (Y (i - 1)).a + (Y (i - 1)).b * h X i

/-- The leading coefficient after using two preceding rows. -/
def W (X : Rows) (i : ℤ) := (X (i - 1)).a - (X (i - 2)).b

/-- An upper bound for the coefficient of the preceding value. -/
def m (X : Rows) (i : ℤ) :=
  (X (i - 1)).diag + (X (i - 1)).d + (X (i - 2)).a

/-- The term saved by retaining the row sums in the elimination. -/
def U := ((Y (i - 1)).a * (Y i).a + (Y (i - 1)).b * u Y i) * N X i

/-- Threshold for the squared coupling after multiplication by `T`. -/
def S := W X i * K X Y i * (Y (i - 1)).diag + U X Y i

end Test

open Test

/-- Local tests in one of the two orders of the rows. -/
structure LocalBounds (n : ℕ) (μ : ℝ) (X Y : Rows) : Prop where
  /-- The forward elimination preserves signs. -/
  h : ∀ i : ℤ, 0 ≤ i → i + 2 ≤ n → 0 < Test.h X i
  /-- The two rows control the coupling. -/
  K : ∀ i : ℤ, 0 ≤ i → i + 2 ≤ n → μ * (X i).b < Test.K X Y i
  /-- The row sums give a nonnegative remainder. -/
  N : ∀ i : ℤ, 0 ≤ i → i + 2 ≤ n → 0 ≤ Test.N X i
  /-- The preceding step survives the elimination. -/
  side : ∀ i : ℤ, 1 ≤ i → i + 2 ≤ n →
    (X i).b * (X (i + 1)).d ≤ (X (i + 1)).a * ((X i).c - 2 * (X i).d)
  /-- The coefficient of the first differences in the earlier rows is positive. -/
  W : ∀ i : ℤ, 1 ≤ i → i + 2 ≤ n → 0 < Test.W X i
  /-- The estimate immediately after the prescribed position. -/
  one : ∀ i : ℤ, 1 ≤ i → i + 2 ≤ n → 2 * μ * T X Y i < (X (i - 1)).a * Test.K X Y i
  /-- The first comparison of the two preceding rows. -/
  first : ∀ i : ℤ, 1 ≤ i → i + 2 ≤ n → T X Y i * m X i < Test.W X i * Test.K X Y i

/-- Local tests and a further inequality beyond the distinguished position `k`. -/
structure Bounds (n : ℕ) (μ : ℝ) (k : ℤ) (X Y : Rows) : Prop extends LocalBounds n μ X Y where
  /-- Remaining indices satisfy the spectral inequality. -/
  after : ∀ i : ℤ, k < i → i + 2 ≤ n → T X Y i * μ ^ 2 < S X Y i

/-- A position and inequalities for both orders of the two equations. -/
structure Certificate (n : ℕ) (μ : ℝ) (k : ℤ) (P : Bool → Rows) : Prop where
  /-- The coupling is positive. -/
  pos : 0 < μ
  /-- The position lies in the retained rows. -/
  range : 0 ≤ k ∧ k < n
  /-- All rows have the required signs and endpoints. -/
  regular : ∀ b, IsRegular n (P b)
  /-- To the left of a positive position the coupling dominates the entire row. -/
  early : k ≠ 0 → ∀ b (i : ℤ), 0 ≤ i → i ≤ k → 12 * (P b i).diag < μ
  /-- Local comparisons in both orders of the equations. -/
  bounds : ∀ b, Bounds n μ k (P b) (P (!b))

end ManyBody.Pentadiagonal

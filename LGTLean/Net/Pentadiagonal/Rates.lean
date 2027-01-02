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
# Two coupled five-diagonal difference equations

Consider two real sequences `x` and `y` on `0, …, n`, extended by zero to negative indices, and a
real matrix `P` of bandwidth two with nonpositive off-diagonal entries. In row `i` write the
entries at the displacements `-2, -1, 1, 2` as `-d, -(c - d), -(a - b), -b`, and let `s` be the sum
of the row, so that the diagonal entry is `a + c + s`. In terms of first differences the equation
`P x = -μ y` takes the form

  `a (x₊ - x) + b (x₊₊ - x₊) = c (x - x₋) + d (x₋ - x₋₋) + s x + μ y`.

A second equation exchanges the two sequences and uses another matrix. Together they describe the
eigenvectors at `μ²` of the product of the two matrices. For a deformation argument the coefficient
`b` is multiplied by a parameter `θ ∈ [0, 1]`; the original equation is the case `θ = 1`, and for
`θ = 0` the next value `x₊` is determined by the preceding ones. This is the relation
`Holds X μ θ x y i`.

The file contains the definitions, in particular the inequalities `Certificate n μ k P` on the
coefficients under which the eigenspace at `μ²` is later shown to be at most one-dimensional. They
refer to a position `k`. They are sufficient conditions, for a matrix result motivated by the
seventh Casimir problem in arXiv:2407.19181v2, lines 883–885. They make no assertion about the
coefficients of the Fock-space operator.

## Main definitions

* `ManyBody.Pentadiagonal.Row`, `ManyBody.Pentadiagonal.Rows`: the coefficients.
* `ManyBody.Pentadiagonal.IsRegular`: signs and conditions at the two ends.
* `ManyBody.Pentadiagonal.Holds`: the difference equation in one row.
* `ManyBody.Pentadiagonal.LocalBounds`, `ManyBody.Pentadiagonal.Bounds`,
  `ManyBody.Pentadiagonal.Certificate`: the inequalities on the coefficients.
-/

namespace ManyBody.Pentadiagonal

/-- The coefficients of row `i` of the equation for the first differences. Here the forward and
backward rates are the absolute values of the off-diagonal entries of the matrix to the right and
to the left of the diagonal. -/
structure Row where
  /-- The sum of the two forward rates, at the displacements `1` and `2`. -/
  a : ℝ
  /-- The forward rate at the displacement `2`. -/
  b : ℝ
  /-- The sum of the two backward rates, at the displacements `-1` and `-2`. -/
  c : ℝ
  /-- The backward rate at the displacement `-2`. -/
  d : ℝ
  /-- The sum of the entries of the row. -/
  s : ℝ

/-- The diagonal entry `a + c + s` of the matrix. -/
def Row.diag (r : Row) : ℝ := r.a + r.c + r.s

/-- The coefficients of all rows, indexed by the integers. Those of the rows `0, …, n` describe the
matrix, and those at `-1` enter some of the inequalities below; the sequences themselves vanish at
negative indices. -/
abbrev Rows := ℤ → Row

/-- Sign conditions on the coefficients of the rows `0, …, n`, conditions at the two ends that
exclude entries outside the matrix, and the smallness of the entries at displacement two. -/
structure IsRegular (n : ℕ) (X : Rows) : Prop where
  /-- The total forward rate is nonnegative, including at the extra index. -/
  a : ∀ i : ℤ, -1 ≤ i → i ≤ n → 0 ≤ (X i).a
  /-- The second forward rate is nonnegative. -/
  b : ∀ i : ℤ, -1 ≤ i → i ≤ n → 0 ≤ (X i).b
  /-- The forward rate at the displacement `1` is positive in all rows but the last one. -/
  forward : ∀ i : ℤ, 0 ≤ i → i < n → (X i).b < (X i).a
  /-- The forward rate at the displacement `2` in row `i - 1` is at most a quarter of the forward
  rate at the displacement `1` in row `i`. -/
  small : ∀ i : ℤ, 1 ≤ i → i < n → 4 * (X (i - 1)).b ≤ (X i).a - (X i).b
  /-- The second backward rate is nonnegative. -/
  d : ∀ i : ℤ, 0 ≤ i → i ≤ n → 0 ≤ (X i).d
  /-- The backward rate at the displacement `-1` is at least that at the displacement `-2`. -/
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

/-- The total backward rate is nonnegative. -/
theorem c (hi : 0 ≤ i) (hin : i ≤ n) : 0 ≤ (X i).c := by
  linarith only [h.d i hi hin, h.backward i hi hin]

/-- The diagonal entries are positive. -/
theorem diag (hi : 0 ≤ i) (hin : i ≤ n) : 0 < (X i).diag := by
  unfold Row.diag
  exact add_pos_of_nonneg_of_pos (add_nonneg (h.a i (by omega) hin) (h.c hi hin)) (h.s i hi hin)

/-- The total forward rate is positive, except in the last row. -/
theorem a_pos (hi : 0 ≤ i) (hin : i < n) : 0 < (X i).a :=
  lt_of_le_of_lt (h.b i (by omega) hin.le) (h.forward i hi hin)

/-- There is no backward step of length two from row `0`. -/
theorem d_zero : (X 0).d = 0 := by
  linarith only [h.d 0 le_rfl (by omega), h.backward 0 le_rfl (by omega), h.start]

end IsRegular

/-- The backward difference `x i - x (i - 1)`. -/
def diff (x : ℤ → ℝ) (i : ℤ) := x i - x (i - 1)

/-- The equation in row `i`, with the coefficient of the second forward difference multiplied by
`θ`. At `θ = 1` this is the original difference equation. -/
def Holds (X : Rows) (μ θ : ℝ) (x y : ℤ → ℝ) (i : ℤ) : Prop :=
  (X i).a * diff x (i + 1) + θ * (X i).b * diff x (i + 2) =
    (X i).c * diff x i + (X i).d * diff x (i - 1) + (X i).s * x i + μ * y i

namespace Test

variable (X Y : Rows) (i : ℤ)

/-- The number `s + 2 c` in row `i`. On increasing sequences it bounds the backward part of the
equation in units of `y i`. -/
def u (Y : Rows) (i : ℤ) := (Y i).s + 2 * (Y i).c

/-- The number `a (i+1) - b i`, the difference of the coefficients with which two consecutive rows
involve `x (i+2)`. -/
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

/-- Inequalities between the coefficients `X` and `Y` of the two matrices, in one of the two
orders, for three or four consecutive rows `i - 2, …, i + 1` with `i + 2 ≤ n` and a coupling `μ`. -/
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

/-- The inequalities `LocalBounds` together with `T μ² < S` for the rows `i` after the position
`k`. -/
structure Bounds (n : ℕ) (μ : ℝ) (k : ℤ) (X Y : Rows) : Prop extends LocalBounds n μ X Y where
  /-- Remaining indices satisfy the spectral inequality. -/
  after : ∀ i : ℤ, k < i → i + 2 ≤ n → T X Y i * μ ^ 2 < S X Y i

/-- The inequalities on two matrices `P false`, `P true`, for a coupling `μ > 0` and a position
`0 ≤ k < n`, which imply that the eigenspace of their product at `μ²` has dimension at most one. -/
structure Certificate (n : ℕ) (μ : ℝ) (k : ℤ) (P : Bool → Rows) : Prop where
  /-- The coupling is positive. -/
  pos : 0 < μ
  /-- The position lies in the retained rows. -/
  range : 0 ≤ k ∧ k < n
  /-- All rows have the required signs and endpoints. -/
  regular : ∀ b, IsRegular n (P b)
  /-- If `k ≠ 0`, the diagonal entries in the rows up to `k` are smaller than `μ / 12`. -/
  early : k ≠ 0 → ∀ b (i : ℤ), 0 ≤ i → i ≤ k → 12 * (P b i).diag < μ
  /-- Local comparisons in both orders of the equations. -/
  bounds : ∀ b, Bounds n μ k (P b) (P (!b))

end ManyBody.Pentadiagonal

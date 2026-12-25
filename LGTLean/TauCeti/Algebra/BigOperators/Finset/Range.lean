/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The Clebsch–Gordan dimension count

The numbers `m + n - 2k + 1` for `k ≤ min m n` are the dimensions of the irreducible representations
in the tensor product of the representations of `SU(2)` of dimensions `m + 1` and `n + 1`. They form
an arithmetic progression with common difference `2` and add up to `(m + 1)(n + 1)`.

## Source

Adapted from `TauCeti/Algebra/BigOperators/Finset/Range.lean` of Tau Ceti
(https://github.com/TauCetiProject/TauCeti), commit c1b405a572ca8a5533de0e2396d51c61330b9871, Apache
2.0. Changes: only the two lemmas used by the Clebsch–Gordan files are kept, and the module
docstring describes them. The copy is deleted once LGTLean requires Tau Ceti, after the toolchain
moves to Tau Ceti's (see `LGTLean/TauCeti/README.md`).
-/

public section

namespace Finset

/-- The sum of the arithmetic progression `D + 1, D + 3, …, D + 2J - 1` of `J` terms with
common difference `2` is `J (D + J)`. -/
theorem sum_range_add_two_mul (D J : ℕ) :
    ∑ j ∈ range J, (D + 2 * j + 1) = J * (D + J) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; ring

/-- The Clebsch–Gordan dimension count: the numbers `m + n - 2k + 1` for `k ≤ min m n` add up to
`(m + 1)(n + 1)`. Reflecting the sum turns the descending terms into the ascending arithmetic
progression starting at `|m - n| + 1`. -/
theorem sum_range_min_add_one_sub_two_mul (m n : ℕ) :
    ∑ k ∈ range (min m n + 1), (m + n - 2 * k + 1) = (m + 1) * (n + 1) := by
  rw [← sum_range_reflect]
  have hrw : ∀ j ∈ range (min m n + 1),
      m + n - 2 * (min m n + 1 - 1 - j) + 1 = (m + n - 2 * min m n) + 2 * j + 1 := by
    intro j hj
    have hj' : j ≤ min m n := by simpa [Nat.lt_succ_iff] using hj
    omega
  rw [sum_congr rfl hrw, sum_range_add_two_mul]
  rcases Nat.le_total m n with h | h
  · rw [Nat.min_eq_left h, show m + n - 2 * m + (m + 1) = n + 1 by omega]
  · rw [Nat.min_eq_right h, show m + n - 2 * n + (n + 1) = m + 1 by omega, mul_comm]

end Finset

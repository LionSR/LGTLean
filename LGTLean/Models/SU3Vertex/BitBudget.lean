/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RowBound
import LGTLean.Models.SU3Vertex.GroundAlgorithm

/-!
# The size of the integers in the tables

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

On the sector with `n + 2` kets, the coefficients of the zero eigenvector of the seventh Casimir
operator solve `n + 1` linear equations (`Q.integerChain n t`, rows `0, …, n`). They are
approximated by solving these equations on intervals of rows. The solution for the rows
`l, …, l + m` is a table of `m + 2` integers, `(Q.integerChain n t).solve l m`. Put

    B = 4 + t + 3n + Σ_i (x_i + y_i)      (`Q.rowScale n t`).

## Main results

Let `p = m + 1` be the number of equations.

* `LGT.SU3Vertex.LoopChart.LoopChain.clip_bound`: the coefficients of all rows have absolute value
  at most `B⁶`.
* `LGT.SU3Vertex.LoopChart.LoopChain.table_bound`: the entries of the table have absolute value at
  most `2^{1 + p (1 + 6 ⌈log₂ B⌉)}`.
* `LGT.SU3Vertex.LoopChart.LoopChain.table_bits`: as natural numbers they are less than
  `2^{2 + p (1 + 6 ⌈log₂ B⌉)}`.

On a sector of dimension `d = n + 2` the intervals used in the search for the centre have
`p ≤ 2 ⌈log₇ (d - 1)⌉ + 1`, and those used for the output with margin `k` have `p ≤ 3k + 1`. So the
number of bits is not proportional to `d`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

variable (Q : LoopChain) (n t : ℕ) {l m i : ℕ}

/-- The coefficients of the equations `l, …, l + m ≤ n`, with the connections to the other rows
removed, have absolute value at most `B⁶`. -/
theorem clip_bound (hs : l + m ≤ n) (i : ℕ) (hi : i < m + 1) :
    ((Q.integerChain n t).clip l m i).Bound ((Q.rowScale n t : ℤ) ^ 6) := by
  obtain ⟨ha, hb, hc, hd⟩ := Q.row_bound n t (show l + i ≤ n by omega)
  simp only [IntegerChain.clip, integerChain, Q.compile_eq n t (show l + i ≤ n by omega)]
  refine ⟨?_, hb, hc, ?_⟩
  · simp only
    split <;> [simp; exact ha]
  · simp only
    split <;> [simp; exact hd]

/-- The number `1 + 6 ⌈log₂ B⌉` of bits by which one equation increases the bound for the
solution. -/
def bitsPerRow := 1 + Nat.clog 2 (Q.rowScale n t) * 6

/-- `2 B⁶ ≤ 2^{1 + 6 ⌈log₂ B⌉}`. -/
theorem per_row : 2 * (Q.rowScale n t : ℤ) ^ 6 ≤ (2 : ℤ) ^ (Q.bitsPerRow n t) := by
  rw [bitsPerRow, pow_add, pow_one, pow_mul]
  have hp : (Q.rowScale n t : ℤ) ≤ 2 ^ Nat.clog 2 (Q.rowScale n t) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _
  gcongr

/-- **Bound for the tables.** The entries of the solution for the `m + 1` equations `l, …, l + m`
have absolute value at most `2^{1 + (m + 1)(1 + 6 ⌈log₂ B⌉)}`. -/
theorem table_bound (hs : l + m ≤ n) (hi : i ≤ m + 1) :
    |lookup ((Q.integerChain n t).solve l m).entries i| ≤
      (2 : ℤ) ^ (1 + Q.bitsPerRow n t * (m + 1)) := by
  simp only [IntegerChain.solve, lookup_table _ _ hi]
  refine (bound_coefficient (Q.clip_bound n t hs) hi).trans ?_
  rw [pow_add (2 : ℤ) 1, pow_one, pow_mul]
  gcongr
  exact Q.per_row n t

/-- The entries of the solution for the `m + 1` equations `l, …, l + m`, as natural numbers, are
less than `2^{2 + (m + 1)(1 + 6 ⌈log₂ B⌉)}`. -/
theorem table_bits (hs : l + m ≤ n) (hi : i ≤ l + m + 1) :
    ((Q.integerChain n t).solve l m).atSite i <
      2 ^ (2 + Q.bitsPerRow n t * (m + 1)) := by
  have hh := Q.table_bound n t hs (show i - l ≤ m + 1 by omega)
  have hh' := (le_abs_self _).trans hh
  change (lookup ((Q.integerChain n t).solve l m).entries (i - l)).toNat < _
  have hx : (lookup ((Q.integerChain n t).solve l m).entries (i - l)).toNat ≤
      2 ^ (1 + Q.bitsPerRow n t * (m + 1)) := by
    rw [Int.toNat_le]
    exact_mod_cast hh'
  exact hx.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end LGT.SU3Vertex.LoopChart.LoopChain

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingMargins
import LGTLean.Models.SU3Vertex.WeightedEnergy
import LGTLean.Net.InversePositive.OneSample
import LGTLean.Net.InversePositive.ColumnLoss

/-!
# The two matrices of a chain satisfy the hypotheses of the one-coordinate theorem

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The nonzero spectrum of the seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` on the sector with
`n + 2` kets is that of `M_A M_B / (H_A H_B)`. Here `M_s = Q.mat s n t`, of order `n + 1`, is the
matrix of `T_s T_s†` in the signed kets `(-1)^j k_j` with excess `t` for `s = false` (`A`) and
`t + 1` for `s = true` (`B`), multiplied by the number `H_s = Q.scale s n t` that clears the
denominators. Put `V(X) = X₀ X₁ X₂` (`volume`), `d_s = center s`, `p_s = adjacent s`. The nonzero
entries of column `j`, where `X = x + j` and `Y = y + n - j`, are

    row j: d_s(X, Y),   row j - 1: -V(X) p_s(X, Y),   row j - 2: -V(X) V(X - 1),
                        row j + 1: -V(Y) p_s(Y, X),   row j + 2: -V(Y) V(Y - 1).

This file collects the properties of `M_A` and `M_B` in the form required by the abstract theorem
that an eigenvector of `M_A M_B` is determined by a single coordinate
(`ManyBody.InversePositive.ShootingPair`). The entries are written at the real triples `X = x + i`
(`leftCounts`) and `Y = y + n - i` (`rightCounts`) of a column `i`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.first_band`: `M_s` has nonpositive off-diagonal entries and
  positive column sums, and above the diagonal the entries `-V(X) p_s(X, Y)` and `-V(X) V(X - 1)`.
* `LGT.SU3Vertex.LoopChart.LoopChain.shooting_pair`: `M_A` and `M_B` satisfy this, and one diagonal
  change of basis turns their outer diagonals into the constant `-T²`, with `T = Q.stepScale n t`,
  and makes the quadratic forms of the shifted matrices smaller than `-T²`.

Both theorems take the Perron–Frobenius theorem for order `n + 1` as the argument `pf`, which is
proved as `ManyBody.InversePositive.perronFor`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The triple `X = x + i` of column `i`, with real entries. -/
def leftCounts (i : Fin (n + 1)) : Fin 3 → ℝ := counts (rise Q.x i.val)
/-- The triple `Y = y + n - i` of column `i`, with real entries. -/
def rightCounts (i : Fin (n + 1)) : Fin 3 → ℝ := counts (rise Q.y (n - i.val))

/-- The product `V(X) = X₀ X₁ X₂` at column `i`. -/
def volumeAt (i : Fin (n + 1)) := volume (Q.leftCounts n i)

/-- The number `p_s(X, Y)` at column `i`: the entry of `M_s` in row `i - 1` is
`-V(X) p_s(X, Y)`. -/
def rateAt (i : Fin (n + 1)) := edgeValue s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ)

/-- The polynomial `colMass s` at column `i`, a bound for the sum of the absolute values of the
column. -/
def columnAt (i : Fin (n + 1)) := colMass s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ)

/-- The triple `X` increases by one in every entry from a column to the next. -/
theorem left_step {i j : Fin (n + 1)} (h : i.val + 1 = j.val) :
    Q.leftCounts n j = Q.leftCounts n i + 1 := by
  rw [leftCounts, leftCounts, ← h, rise_succ, counts_add_one]

/-- The triple `Y` decreases by one in every entry from a column to the next. -/
theorem right_step {i j : Fin (n + 1)} (h : i.val + 1 = j.val) :
    Q.rightCounts n i = Q.rightCounts n j + 1 := by
  rw [rightCounts, rightCounts, show n - i.val = n - j.val + 1 by omega,
    rise_succ, counts_add_one]

/-- The number `T` can be computed from the triples of any column. -/
theorem scale_at (i : Fin (n + 1)) :
    Q.stepScale n t = unitScale (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) / 2 :=
  Q.stepScale_eq n t (show i.val ≤ n by omega)

/-- The diagonal entry of `M_s` in column `i` is `d_s(X, Y)`. -/
theorem site_at (i : Fin (n + 1)) :
    Q.mat s n t i i = siteValue s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [diagonal, leftCounts, rightCounts, siteValue_counts]

/-- **One matrix.** `M_s` is five-diagonal with nonpositive off-diagonal entries and positive
column sums, and its entries above the diagonal are `-V(X) p_s(X, Y)` and `-V(X) V(X - 1)`. -/
theorem first_band (pf : PerronFor (Fin (n + 1))) :
    RightBand (Q.mat s n t) (Q.volumeAt n) (Q.rateAt s n t) := by
  constructor
  · apply (Q.fiveZ s n t).columnZ
    intro j
    apply (Q.abs_col s n t pf j).trans_lt
    rw [Q.site_at]
    exact Shooting.loss_pos s (counts_nonneg _) (counts_nonneg _) (Nat.cast_nonneg t)
  · obtain ⟨i, hi⟩ := Q.hx
    rw [volumeAt, leftCounts, Fin.val_zero, rise_zero]
    exact volume_zero _ hi
  · intro j hj
    exact volume_pos _ (rise_pos _ (show 0 < j.val from hj))
  · intro j hj
    rw [rateAt, leftCounts, rightCounts, edgeValue_counts]
    exact adjacent_pos _ _ _ _ (rise_pos _ (show 0 < j.val from hj))
  · intro i j h
    rw [Q.right_one _ _ _ _ _ h, firstEntry, rateAt, volumeAt, leftCounts, rightCounts,
      edgeValue_counts, mul_comm]
  · intro i j l h h'
    rw [Q.right_two s n t i l (by omega), secondSize, rise_pred _ (by omega),
      show l.val - 1 = j.val by omega]
    rfl

/-- **The pair.** `M_A` and `M_B`, with the weights `Q.weights n t` and `T = Q.stepScale n t`,
satisfy all conditions of `ManyBody.InversePositive.ShootingPair`. -/
theorem shooting_pair (pf : PerronFor (Fin (n + 1))) :
    ShootingPair (Q.mat false n t) (Q.mat true n t) (Q.weights n t) (Q.volumeAt n)
      (Q.rateAt false n t) (Q.rateAt true n t) (Q.stepScale n t) := by
  refine ⟨Q.stepScale_pos n t, Q.weights_pos n t, ?_, ?_, Q.first_band _ n t pf,
    Q.first_band _ n t pf, Q.energy _ _ _, Q.energy _ _ _⟩
  · intro i j h
    rw [Q.weight_step _ _ j i h, shrink, volumeAt, leftCounts]
    have hp := Q.stepScale_pos n t
    field_simp
  · intro i
    rw [volumeAt, leftCounts]
    linarith only [Q.left_volume n t (show i.val ≤ n by omega), Q.stepScale_pos n t]

end LGT.SU3Vertex.LoopChart.LoopChain

end

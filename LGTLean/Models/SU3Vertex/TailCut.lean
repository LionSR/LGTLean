/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.OrderedChain

/-!
# Small columns at the end of the two factors of the seventh Casimir operator

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`.

Let `A = Q.mat false n t` and `B = Q.mat true n t` be the real five-diagonal matrices of `T_A T_A†`
and `T_B T_B†`, with denominators cleared, in chains of `n + 1` kets with the signs `(-1)^j`, which
have `t` unpaired determinants for `A` and `t + 1` for `B`. Their off-diagonal entries are
nonpositive. In the sector with `n + 2` kets the nonzero eigenvalues of the seventh Casimir operator
`(T_A T_B)† T_A T_B` are those of `A B`, divided by `Q.totalScale n t > 0`.

In column `j` let `X = Q.x + j` and `Y = Q.y + n - j` be the triples of link powers
(`Q.leftCounts n j`, `Q.rightCounts n j`), and `v_j = X₀ X₁ X₂` (`Q.volumeAt n j`). Above the
diagonal `A_{j-1,j} = -v_j p_j` and `A_{j-2,j} = -v_j v_{j-1}` with `p_j = Q.rateAt false n t j`,
and `B` has the same form with `q_j = Q.rateAt true n t j`. Let `T = Q.stepScale n t`. Every
eigenvalue `σ² > 0` of `A B`, `σ > 0`, satisfies `σ ≤ T²`.

To prove that the eigenvalues of `A B` are simple one solves the first rows of `A u + σ z = 0`,
`B z + σ u = 0` from positive values at site `0`, with a coupling that grows from `0` to `σ`. In a
*contact* at `i` one of the two components has its first zero, at the site `i + 1`. The entries of
`A` and `B` near `i` then satisfy the inequalities `ManyBody.InversePositive.Contact`.

The argument stops at a *cut* `k` (`ManyBody.InversePositive.EndCut`): either `k = n`, or `k ≥ 2`,
`15 v_k ≤ 2 T`, `15 v_{k+1} ≤ 2 T`, and for `A` and `B` the sums `∑ i ≥ k, |·_{ij}|` are at most
`C = 9 σ / 20` for columns `j ≥ k` and at most `C / 2` for `j = k - 1, k - 2` (`TailBudget`). The
result of this file: if `1 ≤ i`, `i + 2 ≤ n`, and the absolute column sums of both factors are at
most `9 σ / 20` in all columns from `i` on, then `i + 1` is a cut.

It uses `Q.columnAt s n t j`, the value at column `j` of a polynomial that bounds the absolute
column sum. It assumes that both triples are nondecreasing and that `∑ Q.x ≤ ∑ Q.y` (`Q.Arranged`).
The entry in row `k` and column `k - 2` is in absolute value at most the one in row `k` and column
`k - 1`, so it is enough to control the columns from `k - 1` on.

The hypothesis `PerronFor (Fin (n + 1))` is the Perron–Frobenius theorem for nonnegative matrices
of this order, proved as `perronFor`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.tail_budget` — the bounds for the sums beyond the cut.
* `LGT.SU3Vertex.LoopChart.LoopChain.weak_volume` — a small column sum makes `v_j` small.
* `LGT.SU3Vertex.LoopChart.LoopChain.end_cut` — the site `i + 1` is a cut.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

variable {i j k l : Fin (n + 1)} {σ C : ℝ}

/-- Let `k = i + 1`. If the column bounds of the factor `s` are at most `C ≥ 0` in all columns
`j ≥ i`, then the sums of the absolute entries in rows `≥ k` are at most `C` for columns `j ≥ k`
and at most `C / 2` for the columns `k - 1`, `k - 2`. -/
theorem tail_budget (pf : PerronFor (Fin (n + 1))) (hc : 0 ≤ C)
    (hk : i.val + 1 = k.val)
    (hf : ∀ j, i ≤ j → Q.columnAt s n t j ≤ C) :
    TailBudget (Q.mat s n t) k C := by
  have ha := (Q.first_band s n t pf).toColumnZ
  have hn (j) (hj : i ≤ j) : ∑ z, |Q.mat s n t z j| ≤ C :=
    (Q.abs_col s n t pf j).trans (hf j hj)
  refine ⟨hc, fun j hj ↦ (beyond_le _ k j).trans (hn j (by omega)), ?_⟩
  intro j hj
  rcases hj with hj | hj
  · exact ha.exit_cost (hn j (by omega)) (by omega)
  · have hb := ha.off_cost (hn i le_rfl) (show k ≠ i by omega)
    rw [Q.left_one s n t k i hk, abs_neg, abs_of_nonneg (firstEntry_nonneg _ _ _ _)] at hb
    rw [ha.exit_two hj, Q.left_two _ _ _ _ _ hj, abs_neg, abs_of_nonneg (secondSize_nonneg _)]
    have he := Q.back_two s n t j k hj
    rw [show k.val - 1 = i.val by omega] at he
    exact he.trans hb

/-- Let `Q.Arranged` hold and `σ ≤ T²`. If the column bound at a column `j ≥ 1` is at most
`9 σ / 20`, then `15 v_j ≤ 2 T`. -/
theorem weak_volume (pf : PerronFor (Fin (n + 1))) (hq : Q.Arranged)
    (hr : σ ≤ Q.stepScale n t ^ 2) (h : i.val + 1 = j.val)
    (hc : Q.columnAt s n t j ≤ 9 * σ / 20) :
    15 * Q.volumeAt n j ≤ 2 * Q.stepScale n t := by
  have ha := Q.first_band s n t pf
  have hm := ha.off_cost ((Q.abs_col s n t pf j).trans hc) (show i ≠ j by omega)
  rw [ha.one _ _ h, abs_neg] at hm
  have hv := ha.pos j (show 0 < j.val by omega)
  have hp := Q.rate_margin s n t hq j
  apply le_of_mul_le_mul_right _ (Q.stepScale_pos n t)
  linarith only [mul_lt_mul_of_pos_right hp hv,
    (le_abs_self _).trans hm, hr, sq_nonneg (Q.stepScale n t)]

/-- Let `Q.Arranged` hold, `0 < σ ≤ T²`, `1 ≤ i` and `i + 2 ≤ n`. If the column bounds of both
factors are at most `9 σ / 20` in all columns from `i` on, then `i + 1` is a cut. -/
theorem end_cut (pf : PerronFor (Fin (n + 1))) (hq : Q.Arranged)
    (hs : 0 < σ) (hr : σ ≤ Q.stepScale n t ^ 2)
    (hi : 1 ≤ i.val) (hj : i.val + 1 = j.val) (hl : j.val + 1 = l.val)
    (hf : ∀ b k, i ≤ k → Q.columnAt b n t k ≤ 9 * σ / 20) :
    EndCut (Q.mat s n t) (Q.mat (!s) n t) (Q.volumeAt n) (Q.stepScale n t) σ j :=
  Or.inr ⟨by omega, l, hl, Q.weak_volume s n t pf hq hr hj (hf _ _ (by omega)),
    Q.weak_volume s n t pf hq hr hl (hf _ _ (by omega)),
    Q.tail_budget s n t pf (by positivity) hj (hf _),
    Q.tail_budget (!s) n t pf (by positivity) hj (hf _)⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingBands
import LGTLean.Models.SU3Vertex.FullColumns
import LGTLean.Net.InversePositive.Endpoint

/-!
# Chains with ordered triples, and bounds for their column sums

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The seventh Casimir operator is described on the chain by two five-diagonal matrices
`M_s = Q.mat s n t`, whose column `i` has the triples `X = x + i` (`leftCounts`) and `Y = y + n - i`
(`rightCounts`). The polynomial `wholeValue c s z n` bounds the column sums of absolute values for
triples `X = (i, i + A, i + A + B)`, `Y = (j, j + C, j + C + D)` with `i + j = n`, whose gaps are
given by parameters `z ∈ ℝ⁷` in one of the three cases `c : Chamber` for `2A + B ≤ 2C + D`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.Arranged`: `x` and `y` are nondecreasing and
  `Σ_i x_i ≤ Σ_i y_i`. Sorting the triples and reversing the chain reduce the general case to this
  one, as far as the matrices are concerned.
* `LGT.SU3Vertex.LoopChart.LoopChain.Represents`: the parameters `z` in the case `c` have the gaps
  of the chain.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.represent`: an arranged chain has such parameters.
* `LGT.SU3Vertex.LoopChart.LoopChain.Represents.columns`: every column of `M_s` has sum of absolute
  values at most `wholeValue c s z n`.
* `LGT.SU3Vertex.LoopChart.LoopChain.chamber_at`: for `1 ≤ i ≤ n - 2` the parameters can be chosen
  such that the triples of column `i` are `left c z` and `right c z`.

The column bound uses the Perron–Frobenius theorem for matrices of order `n + 1` as the argument
`pf`, which is proved as `ManyBody.InversePositive.perronFor`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open Shooting

/-- The triples `x` and `y` of the chain are nondecreasing and `Σ_i x_i ≤ Σ_i y_i`. -/
structure Arranged : Prop where
  /-- `x₀ ≤ x₁ ≤ x₂`. -/
  first : InOrder (counts Q.x)
  /-- `y₀ ≤ y₁ ≤ y₂`. -/
  second : InOrder (counts Q.y)
  /-- `Σ_i x_i ≤ Σ_i y_i`. -/
  towards : ∑ i, Q.x i ≤ ∑ i, Q.y i

/-- A nondecreasing triple of natural numbers with a zero entry has first entry zero. -/
private theorem first_zero (x : Fin 3 → ℕ) (hx : ∃ i, x i = 0)
    (ho : InOrder (counts x)) : x 0 = 0 := by
  obtain ⟨i, hi⟩ := hx
  have h₀ : x 0 ≤ x 1 := by exact_mod_cast (show (x 0 : ℝ) ≤ x 1 from ho.1)
  have h₁ : x 1 ≤ x 2 := by exact_mod_cast (show (x 1 : ℝ) ≤ x 2 from ho.2)
  have hl : x 0 ≤ x i := by
    fin_cases i
    · exact le_rfl
    · exact h₀
    · exact h₀.trans h₁
  exact Nat.eq_zero_of_le_zero (hl.trans_eq hi)

/-- Adding the same number to all entries of a triple preserves the order. -/
private theorem order_add (x : Fin 3 → ℕ) (ho : InOrder (counts x)) (m : ℕ) :
    InOrder (counts (rise x m)) := by
  simpa [InOrder, counts, rise] using ho

/-- The triple `X = x + i` of every column of an arranged chain is nondecreasing. -/
theorem ordered_left (hq : Q.Arranged) (i : Fin (n + 1)) :
    InOrder (Q.leftCounts n i) := order_add _ hq.first _

/-- The triple `Y = y + n - i` of every column of an arranged chain is nondecreasing. -/
theorem ordered_right (hq : Q.Arranged) (i : Fin (n + 1)) :
    InOrder (Q.rightCounts n i) := order_add _ hq.second _

/-- For an arranged chain, `7 T < 4 p_s(X, Y)` at every column, with `T = Q.stepScale n t`. -/
theorem rate_margin (hq : Q.Arranged) (i : Fin (n + 1)) :
    7 * Q.stepScale n t < 4 * Q.rateAt s n t i := by
  rw [Q.scale_at n t i, rateAt]
  linarith only [edge_margin s (x := Q.leftCounts n i) (y := Q.rightCounts n i)
    (counts_nonneg _) (counts_nonneg _)
    (Nat.cast_nonneg t) (Q.ordered_left n hq i) (Q.ordered_right n hq i)]

/-- The parameters `z ≥ 0` in the case `c` describe the chain: `z_6 = t`, and the triples of column
`i` are those with the gaps of `z` at the distances `i` and `n - i` from the ends. -/
structure Represents (c : Chamber) (z : Fin 7 → ℝ) : Prop where
  /-- All parameters are nonnegative. -/
  nonneg : ∀ k, 0 ≤ z k
  /-- The last parameter is the excess `t`. -/
  excess : z 6 = (t : ℝ)
  /-- The triple `X = x + i` has the first two gaps of `z` and the least entry `i`. -/
  asc : ∀ i : Fin (n + 1), wholeLeft c z i.val = Q.leftCounts n i
  /-- The triple `Y = y + n - i` has the last two gaps of `z` and the least entry `n - i`. -/
  desc : ∀ i : Fin (n + 1), wholeRight c z ((n - i.val : ℕ) : ℝ) = Q.rightCounts n i

/-- An arranged chain is represented by parameters `z` in one of the three cases. The parameters
`z_4` and `z_5`, which do not enter the gaps, can be prescribed. -/
theorem represent (hq : Q.Arranged) (i j : ℕ) :
    ∃ c : Chamber, ∃ z : Fin 7 → ℝ, Q.Represents n t c z ∧ z 4 = (i : ℝ) ∧ z 5 = (j : ℝ) := by
  have hx := first_zero Q.x Q.hx hq.first
  have hy := first_zero Q.y Q.hy hq.second
  have h₁ : (Q.x 1 : ℝ) ≤ Q.x 2 := hq.first.2
  have h₂ : (Q.y 1 : ℝ) ≤ Q.y 2 := hq.second.2
  have h₃ : (Q.x 1 : ℝ) + Q.x 2 ≤ Q.y 1 + Q.y 2 := by
    have h₄ := hq.towards
    simp only [Fin.sum_univ_three, hx, hy, zero_add] at h₄
    exact_mod_cast h₄
  obtain ⟨c, z, hz, ha, hb, hc, hd, hu, hv, hw⟩ := chamber (Nat.cast_nonneg (Q.x 1))
    (sub_nonneg.mpr h₁) (Nat.cast_nonneg (Q.y 1)) (sub_nonneg.mpr h₂)
    (by linarith only [h₃]) (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_nonneg t)
  refine ⟨c, z, ⟨hz, hw, ?_, ?_⟩, hu, hv⟩
  · intro u
    funext k
    fin_cases k <;> simp [wholeLeft, ha, hb, leftCounts, counts, rise, hx] <;> ring
  · intro u
    funext k
    fin_cases k <;> simp [wholeRight, hc, hd, rightCounts, counts, rise, hy] <;> ring

variable {Q n t} {c : Chamber} {z : Fin 7 → ℝ}

/-- **Column bound.** The sum of the absolute values of every column of `M_s` is at most
`wholeValue c s z n`. -/
theorem Represents.columns (h : Q.Represents n t c z) (pf : PerronFor (Fin (n + 1)))
    (i : Fin (n + 1)) :
    ∑ j, |Q.mat s n t j i| ≤ wholeValue c s z n := by
  have hh := whole_column c s h.nonneg (Nat.cast_nonneg i.val) (Nat.cast_nonneg (n - i.val))
  rw [wholeMass, h.asc, h.desc i, h.excess, ← Nat.cast_add, Nat.add_sub_of_le (by omega)] at hh
  exact (Q.abs_col s n t pf i).trans hh

/-- If `r` is at most the product of any two column bounds for `M_A` and `M_B` (`ColumnLimit`),
then `r ≤ wholeValue c false z n · wholeValue c true z n`. -/
theorem Represents.limit (h : Q.Represents n t c z) (pf : PerronFor (Fin (n + 1)))
    {r : ℝ} (hl : ColumnLimit (Q.mat false n t) (Q.mat true n t) r) :
    r ≤ wholeValue c false z n * wholeValue c true z n :=
  hl _ _ (h.columns false pf) (h.columns true pf)

variable (Q n t)

/-- For an arranged chain and a column `i` with `1 ≤ i` and `i + 2 ≤ n` there are parameters
`z ≥ 0` in one of the three cases that represent the chain, and for which the triples of column `i`
are `left c z` and `right c z`, with `i = z_4 + 1` and `n - i = z_5 + 2`. -/
theorem chamber_at (hq : Q.Arranged) (i : Fin (n + 1)) (hi : 1 ≤ i.val) (hj : i.val + 2 ≤ n) :
    ∃ c : Chamber, ∃ z : Fin 7 → ℝ, Q.Represents n t c z ∧
      left c z = Q.leftCounts n i ∧ right c z = Q.rightCounts n i ∧
      z 4 + 1 = (i.val : ℝ) ∧ z 5 + 2 = ((n - i.val : ℕ) : ℝ) := by
  obtain ⟨c, z, h, hu, hv⟩ := Q.represent n t hq (i.val - 1) (n - i.val - 2)
  rw [Nat.cast_sub hi, Nat.cast_one] at hu
  rw [Nat.cast_sub (show 2 ≤ n - i.val by omega), Nat.cast_ofNat] at hv
  have hl : z 4 + 1 = (i.val : ℝ) := by rw [hu, sub_add_cancel]
  have hr : z 5 + 2 = ((n - i.val : ℕ) : ℝ) := by rw [hv, sub_add_cancel]
  refine ⟨c, z, h, ?_, ?_, hl, hr⟩
  · change wholeLeft c z (z 4 + 1) = _
    rw [hl, h.asc]
  · change wholeRight c z (z 5 + 2) = _
    rw [hr, h.desc i]

end LGT.SU3Vertex.LoopChart.LoopChain

end

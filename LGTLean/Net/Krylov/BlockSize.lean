/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.LocalBlocks
import LGTLean.Net.Krylov.SearchBound
import Mathlib.Order.Interval.Finset.Nat

/-!
# The total size of the blocks used for a window

Let `D : RatioData n` consist of sequences `X, Y, p, q`, positive except for `X 0 = Y (n+1) = 0`,
with `16 X (i+1) q i ≤ p (i+1) p i` and `16 Y (i+1) p (i+1) ≤ q i q (i+1)`, and consider the system

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`,  `0 ≤ i ≤ n`.

For a positive solution `z`, the ratios `z (i+1) / z i` are needed for the steps from `i` to `i + 1`
between sites within distance `w + 1` of a site `j ≤ n + 1`, that is, for the rows `i ≤ n` with
`j - (w + 1) ≤ i ≤ j + w`. They are read from kernel vectors of blocks: block `b` supplies the
ratios for the rows `i` with `i / (k + 1) = b` and has at most `3 k + 2` unknowns, where `k` is a
margin that determines the accuracy. This file lists the blocks that are needed (`blocks`) and
bounds their total number of unknowns by `6 (w + 1 + k)`. Together with the bisection that finds the
centre `D.seek`, and if `D.seek ≤ n + 1`, the local systems have at most

  `10 √(n+1) + 6 (w + 1 + k)`

unknowns in total (`totalWork_le`).
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

/-- The numbers `i / (k + 1)` of the blocks for the rows `i` between `j - (w + 1)` and
`min n (j + w)`. -/
def blocks (n j w k : ℕ) :=
  Icc ((j - (w + 1)) / (k + 1)) (min n (j + w) / (k + 1))

/-- The total number of unknowns of the blocks needed for the window of radius `w + 1` around
`j`. -/
def blockWork (n j w k : ℕ) := ∑ b ∈ blocks n j w k, (extent n k b + 2)

/-- The block of every row between `j - (w + 1)` and `min n (j + w)` is in the list. -/
theorem block_mem {n j w i : ℕ} (hi : i ≤ n) (hl : j ≤ i + (w + 1)) (hr : i ≤ j + w)
    (k : ℕ) : i / (k + 1) ∈ blocks n j w k :=
  mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩

/-- The block needed for the step from distance `i` to distance `i + 1` of `j`, to the left or to
the right, is in the list if `i < w + 1` and the step stays in `0, …, n + 1`. -/
theorem edge_mem {n j w i : ℕ} (hj : j ≤ n + 1) (b : Bool) (hk : i < w + 1)
    (hi : i < Rates.length (n + 1) j b) (k : ℕ) :
    (if b then j - (i + 1) else j + i) / (k + 1) ∈ blocks n j w k := by
  apply block_mem <;> cases b <;> simp [Rates.length] at hi ⊢ <;> omega

private theorem bins (a b k : ℕ) (h : a ≤ b) :
    (Icc (a / (k + 1)) (b / (k + 1))).card * (k + 1) ≤ b - a + 2 * k + 1 := by
  have hu : a % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
  have he := Nat.div_add_mod a (k + 1)
  rw [Nat.mul_comm _ (a / (k + 1))] at he
  have hh := Nat.div_mul_le_self b (k + 1)
  have ht : a / (k + 1) ≤ b / (k + 1) := Nat.div_le_div_right h
  rw [Nat.card_Icc, Nat.sub_mul, Nat.add_mul, one_mul]
  omega

/-- The blocks for a window of radius `w + 1` around `j ≤ n + 1` with margin `k` have at most
`6 (w + 1 + k)` unknowns in total. -/
theorem blockWork_le {n j : ℕ} (hj : j ≤ n + 1) (w k : ℕ) :
    blockWork n j w k ≤ 6 * (w + 1 + k) := by
  have hb := bins (j - (w + 1)) (min n (j + w)) k (by omega)
  have hc : (blocks n j w k).card * (k + 1) ≤ 2 * (w + 1 + k) := hb.trans (by omega)
  refine le_trans (sum_le_sum (s := blocks n j w k) (g := fun _ ↦ (k + 1) * 3)
    (fun b _ ↦ (extent_bound n k b).trans ((min_le_right _ _).trans (by omega)))) ?_
  rw [sum_const, smul_eq_mul, ← mul_assoc]
  omega

/-- The number of unknowns of all local systems: those of the bisection for the centre and those of
the blocks. -/
def totalWork {n : ℕ} (D : RatioData n) (w k : ℕ) :=
  (scan D.probe (Nat.clog 2 (n + 1)) 0 (n + 1)).2 + blockWork n D.seek w k

/-- If `D.seek ≤ n + 1`, all local systems together have at most `10 √(n+1) + 6 (w + 1 + k)`
unknowns. -/
theorem totalWork_le {n : ℕ} {D : RatioData n} (hj : D.seek ≤ n + 1) (w k : ℕ) :
    (totalWork D w k : ℝ) ≤ 10 * Real.sqrt (n + 1) + 6 * (w + 1 + k) := by
  have hs := (scan_spec D.probe (comparisonSize_le n) (Nat.clog 2 (n + 1)) 0 (n + 1)).2
  rw [totalWork, Nat.cast_add]
  exact add_le_add (le_trans (by exact_mod_cast hs) (search_bound n))
    (by exact_mod_cast blockWork_le hj w k)

end RatioData

end ManyBody.FourTerm

end

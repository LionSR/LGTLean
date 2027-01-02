/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.LocalBlocks
import LGTLean.Net.Krylov.SearchBound
import Mathlib.Order.Interval.Finset.Nat

/-!
# Total size of the overlapping blocks

Consecutive output edges use the same solve until the block
number changes. The blocks can be traversed outwards in two
passes, saving the central data for the beginning of each.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

/-- Both endpoints of every used edge lie in the output interval.
Include all blocks meeting this range. -/
def blocks (n j w k : ℕ) :=
  Icc ((j - (w + 1)) / (k + 1)) (min n (j + w) / (k + 1))

def blockWork (n j w k : ℕ) := ∑ b ∈ blocks n j w k, (extent n k b + 2)

theorem block_mem {n j w i : ℕ} (hi : i ≤ n) (hl : j ≤ i + (w + 1)) (hr : i ≤ j + w)
    (k : ℕ) : i / (k + 1) ∈ blocks n j w k :=
  mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩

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

theorem blockWork_le {n j : ℕ} (hj : j ≤ n + 1) (w k : ℕ) :
    blockWork n j w k ≤ 6 * (w + 1 + k) := by
  have hb := bins (j - (w + 1)) (min n (j + w)) k (by omega)
  have hc : (blocks n j w k).card * (k + 1) ≤ 2 * (w + 1 + k) := hb.trans (by omega)
  refine le_trans (sum_le_sum (s := blocks n j w k) (g := fun _ ↦ (k + 1) * 3)
    (fun b _ ↦ (extent_bound n k b).trans ((min_le_right _ _).trans (by omega)))) ?_
  rw [sum_const, smul_eq_mul, ← mul_assoc]
  omega

/-- Search and block sizes, using one copy of each block. -/
def totalWork {n : ℕ} (D : RatioData n) (w k : ℕ) :=
  (scan D.probe (Nat.clog 2 (n + 1)) 0 (n + 1)).2 + blockWork n D.seek w k

theorem totalWork_le {n : ℕ} {D : RatioData n} (hj : D.seek ≤ n + 1) (w k : ℕ) :
    (totalWork D w k : ℝ) ≤ 10 * Real.sqrt (n + 1) + 6 * (w + 1 + k) := by
  have hs := (scan_spec D.probe (comparisonSize_le n) (Nat.clog 2 (n + 1)) 0 (n + 1)).2
  rw [totalWork, Nat.cast_add]
  exact add_le_add (le_trans (by exact_mod_cast hs) (search_bound n))
    (by exact_mod_cast blockWork_le hj w k)

end RatioData

end ManyBody.FourTerm

end

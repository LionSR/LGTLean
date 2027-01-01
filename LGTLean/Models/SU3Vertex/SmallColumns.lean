/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.UniversalBand
import LGTLean.Net.Krylov.SimplexReconstruction

/-!
# A calibration set using at most five kets per sector

The integer simplex of order twelve has six link exponents and one triple
exponent. Translate the triple exponent by one to avoid every zero denominator.
A complete forward or reverse cycle uses three link exponents. Thus even the
largest sector touched by the simplex has dimension at most five.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Simplex

/-- Seven nonnegative integers of total weight at most twelve. -/
abbrev CalibrationNode := Node (Fin 7) 12

def calibrationPowers (a : CalibrationNode) : KetPowers :=
  fun i ↦ a.val i + if i = 6 then 1 else 0

theorem calibrationPowers_sum (a : CalibrationNode) :
    ∑ i, calibrationPowers a i ≤ 13 := by
  simpa [calibrationPowers, Finset.sum_add_distrib] using Nat.succ_le_succ (sum_le a)

theorem calibrationPowers_pos (a : CalibrationNode) (I : Fin 3) :
    0 < legSize (calibrationPowers a) I := by
  fin_cases I <;> simp [legSize, calibrationPowers]

/-- A single column, stored in offset order and padded with zeros, of a
sector matrix of order at most five. -/
def IsSmallColumn (s : Bool) (u : KetPowers) (y : Fin 9 → ℚ) : Prop :=
  ∃ (t a b c d e f : ℕ) (i : Fin (chainLength d e f + 1)), ∃ A,
    a * b * c = 0 ∧ chainLength d e f + 1 ≤ 5 ∧ columnPowers t a b c d e f i = u ∧
    IsCasimirBand s t a b c d e f A ∧
    ∀ k, y k = ∑ l ∈ casimirWindow i, if k = bandOffset i l then A l i else 0

theorem exists_smallColumn (s : Bool) (p : CalibrationNode) :
    ∃ y, IsSmallColumn s (calibrationPowers p) y := by
  let u := calibrationPowers p
  let m := min (u 0) (min (u 1) (u 2))
  let d := u 3 + m
  let e := u 4 + m
  let f := u 5 + m
  have hm : m ≤ chainLength d e f := by unfold d e f chainLength; omega
  let i : Fin (chainLength d e f + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have h0 : (u 0 - m) * (u 1 - m) * (u 2 - m) = 0 := by
    simp only [mul_eq_zero, m]
    omega
  have hn : chainLength d e f + 1 ≤ 5 := by
    have hs : ∑ j, u j ≤ 13 := calibrationPowers_sum p
    rw [show (∑ j, u j) = u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 from
      by simp [Fin.sum_univ_succ]; omega] at hs
    have ht : 0 < u 6 := by simp [u, calibrationPowers]
    unfold d e f chainLength m
    omega
  obtain ⟨A, hA⟩ := exists_casimirBand s (u 6) d e f h0
  refine ⟨fun k ↦ ∑ l ∈ casimirWindow i, if k = bandOffset i l then A l i else 0,
    u 6, u 0 - m, u 1 - m, u 2 - m, d, e, f, i, A, h0, hn, ?_, hA, fun _ ↦ rfl⟩
  change columnPowers _ _ _ _ _ _ _ _ = u
  funext j
  fin_cases j <;> simp [columnPowers, i, d, e, f, m]

/-- The polynomial value at a calibration node is the recorded local entry
times the denominator for that node. This includes zeros outside the chain. -/
theorem IsSmallColumn.eval {s : Bool} {p : CalibrationNode} {y : Fin 9 → ℚ}
    (hy : IsSmallColumn s (calibrationPowers p) y) {P : Fin 9 → KetPolynomial}
    (hP : ∀ j, IsSample s (samplePoint j) (P j)) (k : Fin 9) :
    atPowers (calibrationPowers p) (bandPolynomials P k) =
      (ketDenom (calibrationPowers p) : ℚ) * y k := by
  obtain ⟨t, a, b, c, d, e, f, i, A, -, -, he, hA, hc⟩ := hy
  have h := calibrationPowers_pos p
  rw [← he] at h
  rw [← he, atPowers_bandPolynomials hA hP i h, hc, Finset.mul_sum]
  simp only [mul_ite, mul_zero]

end LGT.SU3Vertex

end

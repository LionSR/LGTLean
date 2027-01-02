/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.UniversalBand
import LGTLean.Net.Krylov.SimplexReconstruction

/-!
# Columns of the seventh Casimir matrices in sectors of dimension at most five

The kets `chainKet s t a b c d e f i`, `0 ≤ i ≤ min d (min e f)`, of a sector of a trivalent `SU(3)`
vertex have the powers `a + i, b + i, c + i` of the links `L†₀₁, L†₁₂, L†₂₀`, the powers
`d - i, e - i, f - i` of `L†₁₀, L†₂₁, L†₀₂`, and `t` unpaired determinants of the species `s`
(`false` for `T_A†`, `true` for `T_B†`), where `a b c = 0`. We write `u_i` (`columnPowers`) for
these seven numbers. The sector has dimension `n = min d (min e f) + 1`.

The seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) acts by a rational matrix
`A`, `C_T ket_i = ∑ l, A_{li} ket_l`, with `A_{li} = 0` for `|l - i| > 4` and `A_{li} ≠ 0` for
`|l - i| = 4` (`IsCasimirBand`).

Let `m_I(u)` be the number of bosons on leg `I`, and `D(u) = ∏ I, m_I (m_I + 1)` (`ketDenom`). The
`m_I` and `D` are the same for all kets of a sector.

A calibration node `p` consists of seven natural numbers with sum at most `12`. We associate with
it the ket with the powers `u(p)`, equal to `p` except that the number of determinants is raised
by one (`calibrationPowers`). So every leg carries a boson, and `D(u(p)) ≠ 0`. Since a complete
circuit of links uses three of the numbers, such a ket lies in a sector of dimension at most five.

This file proves that the nine entries `A_{li}`, `|l - i| ≤ 4`, of the column of such a ket
determine the values at `u(p)` of the nine polynomials `R_k` that give the matrix in all sectors
(`InterpolateBand.lean`): `R_k(u(p)) = D(u(p)) y_k`, where `y_k` is the entry with
`l - i + 4 = k`, or zero if there is no such row. Since a polynomial of degree at most `12` in
seven variables is determined by its values at these nodes, the matrices of dimension at most five
determine all others (`SmallSectorFormula.lean`).

## Main definitions

* `LGT.SU3Vertex.CalibrationNode`, `LGT.SU3Vertex.calibrationPowers` — the nodes and their kets.
* `LGT.SU3Vertex.IsSmallColumn` — a column of a matrix of order at most five.

## Main results

* `LGT.SU3Vertex.exists_smallColumn` — every node gives such a column.
* `LGT.SU3Vertex.IsSmallColumn.eval` — the values of the polynomials.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Simplex

/-- Seven natural numbers with sum at most twelve. -/
abbrev CalibrationNode := Node (Fin 7) 12

/-- The powers of the ket of a node: the seven numbers, with the number of determinants raised by
one. -/
def calibrationPowers (a : CalibrationNode) : KetPowers :=
  fun i ↦ a.val i + if i = 6 then 1 else 0

/-- The sum of the powers of the ket of a node is at most `13`. -/
theorem calibrationPowers_sum (a : CalibrationNode) :
    ∑ i, calibrationPowers a i ≤ 13 := by
  simpa [calibrationPowers, Finset.sum_add_distrib] using Nat.succ_le_succ (sum_le a)

/-- Every leg of the ket of a node carries a boson. -/
theorem calibrationPowers_pos (a : CalibrationNode) (I : Fin 3) :
    0 < legSize (calibrationPowers a) I := by
  fin_cases I <;> simp [legSize, calibrationPowers]

/-- The vector `y` of nine numbers is the column of the ket with powers `u` in the matrix of the
seventh Casimir operator in a sector of dimension at most five: `y_k` is the entry in row `l` for
`k = l - i + 4`, where `i` is the index of the ket, and `0` if there is no such row. -/
def IsSmallColumn (s : Bool) (u : KetPowers) (y : Fin 9 → ℚ) : Prop :=
  ∃ (t a b c d e f : ℕ) (i : Fin (chainLength d e f + 1)), ∃ A,
    a * b * c = 0 ∧ chainLength d e f + 1 ≤ 5 ∧ columnPowers t a b c d e f i = u ∧
    IsCasimirBand s t a b c d e f A ∧
    ∀ k, y k = ∑ l ∈ casimirWindow i, if k = bandOffset i l then A l i else 0

/-- The ket of every node lies in a sector of dimension at most five, so it has such a column `y`.
-/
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

/-- The value of the polynomial `R_k` at the ket of a node is `D(u(p)) y_k`, for every `k`,
including those without a row of the matrix. -/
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

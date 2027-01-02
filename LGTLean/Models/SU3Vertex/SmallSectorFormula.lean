/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.SmallColumns

/-!
# The seventh Casimir operator in all sectors from sectors of dimension at most five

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

A calibration table `T` (`IsCalibration s T`) contains for each node `p` the nine entries `T p k`
of the corresponding column of the matrix of `C_T` in a sector of dimension at most five. It is
finite.

**Theorem.** From a calibration table one obtains the matrix of `C_T` in every sector: let `R_k`
be the unique polynomial over `ℚ` of total degree at most `12` with `R_k(u(p)) = D(u(p)) T p k`
for all nodes `p` (`fromSmallSectors T k`, an explicit interpolation formula). Then
`A_{li} = R_{l-i+4}(u_i) / D` in all sectors.

This concerns the entries of the operator in arXiv:2407.19181v2, Eq. (67). It does not reduce the
simplicity of the spectrum to finitely many cases.

## Main definitions

* `LGT.SU3Vertex.IsCalibration` — a calibration table.
* `LGT.SU3Vertex.fromSmallSectors` — the interpolated polynomials.

## Main results

* `LGT.SU3Vertex.IsCalibration.all_sectors` — the theorem.
* `LGT.SU3Vertex.exists_calibration` — a calibration table exists.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Simplex

/-- The translation of the nodes by one unit in the number of determinants. -/
def tripleShift (i : Fin 7) : ℚ := if i = 6 then 1 else 0

/-- Evaluation at the translated node is evaluation at the powers of its ket. -/
theorem point_calibration (a : CalibrationNode) :
    eval (point tripleShift a) = atPowers (calibrationPowers a) := by
  have he : point tripleShift a = fun i ↦ (calibrationPowers a i : ℚ) := by
    funext i
    by_cases hi : i = 6 <;> simp [point, tripleShift, calibrationPowers, hi, add_comm]
  rw [he]
  rfl

/-- For every node the row `T p` of the table is the column of its ket in the matrix of the
seventh Casimir operator in a sector of dimension at most five. -/
def IsCalibration (s : Bool) (T : CalibrationNode → Fin 9 → ℚ) : Prop :=
  ∀ a, IsSmallColumn s (calibrationPowers a) (T a)

/-- A calibration table exists for each species. -/
theorem exists_calibration (s : Bool) : ∃ T, IsCalibration s T := by
  choose T hT using exists_smallColumn s
  exact ⟨T, hT⟩

/-- The polynomial of total degree at most `12` with the value `D(u(p)) T p k` at the ket of each
node `p`. -/
def fromSmallSectors (T : CalibrationNode → Fin 9 → ℚ) (k : Fin 9) : KetPolynomial :=
  interpolate tripleShift fun a ↦ (ketDenom (calibrationPowers a) : ℚ) * T a k

/-- The interpolated polynomials have total degree at most `12`. -/
theorem totalDegree_fromSmallSectors (T : CalibrationNode → Fin 9 → ℚ) (k : Fin 9) :
    (fromSmallSectors T k).totalDegree ≤ 12 :=
  totalDegree_interpolate _ _

/-- The polynomials interpolated from a calibration table are the polynomials `R_k` that give the
matrix in every sector. -/
theorem IsCalibration.polynomials {s : Bool} {T : CalibrationNode → Fin 9 → ℚ}
    (hT : IsCalibration s T) {P : Fin 9 → KetPolynomial}
    (hP : ∀ j, IsSample s (samplePoint j) (P j)) :
    fromSmallSectors T = bandPolynomials P := by
  funext k
  have he (a : CalibrationNode) :
      eval (point tripleShift a) (bandPolynomials P k) =
        (ketDenom (calibrationPowers a) : ℚ) * T a k := by
    rw [point_calibration]
    exact (hT a).eval hP k
  simpa only [he, fromSmallSectors] using interpolate_eq tripleShift
    (totalDegree_bandPolynomials (fun j ↦ (hP j).1) k)

/-- **All sectors from finitely many columns.** Let `T` be a table of columns from sectors of
dimensions one to five. Then in every sector the matrix of the seventh Casimir operator has the
entries `R_{l-i+4}(u_i) / D`, where the `R_k` are the polynomials interpolated from `T`. -/
theorem IsCalibration.all_sectors {s : Bool} {T : CalibrationNode → Fin 9 → ℚ}
    (hT : IsCalibration s T) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0) :
    IsCasimirBand s t a b c d e f (bandMatrix (fromSmallSectors T) t a b c d e f) := by
  choose P hP using fun j ↦ exists_ratSample s (samplePoint_ne_zero j)
  obtain ⟨A, hA⟩ := exists_casimirBand s t d e f h0
  rwa [hT.polynomials hP, ← hA.eq_bandMatrix h0 hP]

end LGT.SU3Vertex

end

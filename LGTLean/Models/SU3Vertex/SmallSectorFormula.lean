/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.SmallColumns

/-!
# All seventh Casimir matrices from sectors of order at most five

For each species the input is a fixed finite table. Each row is a single
column of an order-at-most-five sector, padded with zeros. The reconstruction
uses the explicit simplex interpolation formula over ℚ. The table need only
be generated once, independently of the desired sector size.

This reduces the calculation of the entries of the operator in
arXiv:2407.19181v2, Eq. (67). It does not reduce the simplicity conjecture
to checking finitely many spectra.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Simplex

/-- The calibration set is translated by one unit in the triple coordinate. -/
def tripleShift (i : Fin 7) : ℚ := if i = 6 then 1 else 0

theorem point_calibration (a : CalibrationNode) :
    eval (point tripleShift a) = atPowers (calibrationPowers a) := by
  have he : point tripleShift a = fun i ↦ (calibrationPowers a i : ℚ) := by
    funext i
    by_cases hi : i = 6 <;> simp [point, tripleShift, calibrationPowers, hi, add_comm]
  rw [he]
  rfl

/-- The only input consists of the small columns. -/
def IsCalibration (s : Bool) (T : CalibrationNode → Fin 9 → ℚ) : Prop :=
  ∀ a, IsSmallColumn s (calibrationPowers a) (T a)

theorem exists_calibration (s : Bool) : ∃ T, IsCalibration s T := by
  choose T hT using exists_smallColumn s
  exact ⟨T, hT⟩

/-- Polynomial entries reconstructed from the finite table. -/
def fromSmallSectors (T : CalibrationNode → Fin 9 → ℚ) (k : Fin 9) : KetPolynomial :=
  interpolate tripleShift fun a ↦ (ketDenom (calibrationPowers a) : ℚ) * T a k

theorem totalDegree_fromSmallSectors (T : CalibrationNode → Fin 9 → ℚ) (k : Fin 9) :
    (fromSmallSectors T k).totalDegree ≤ 12 :=
  totalDegree_interpolate _ _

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

/-- **Finite calibration for unbounded sectors.** From a table consisting only
of columns in dimensions one to five, reconstruct the action of the seventh
Casimir in all sectors with arbitrarily large irrep labels. Together with
`IsCasimirBand.apply`, at most nine evaluations of fixed polynomials over ℚ
are needed per input ket. -/
theorem IsCalibration.all_sectors {s : Bool} {T : CalibrationNode → Fin 9 → ℚ}
    (hT : IsCalibration s T) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0) :
    IsCasimirBand s t a b c d e f (bandMatrix (fromSmallSectors T) t a b c d e f) := by
  choose P hP using fun j ↦ exists_ratSample s (samplePoint_ne_zero j)
  obtain ⟨A, hA⟩ := exists_casimirBand s t d e f h0
  rwa [hT.polynomials hP, ← hA.eq_bandMatrix h0 hP]

end LGT.SU3Vertex

end

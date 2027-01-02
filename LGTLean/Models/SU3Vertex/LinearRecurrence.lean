/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.BandCharpoly
import LGTLean.Models.SU3Vertex.SmallSectorFormula
import LGTLean.Net.Krylov.TableSize

/-!
# Linear-length determinant calculation for the seventh Casimir

For dimension `n = m + 4` the input matrix is given by nine fixed polynomials
over ℚ. Forward substitution with four columns uses at most eight earlier
rows. This leaves just a four by four determinant and a product of `m` pivots.
There is no exceptional spectral parameter. The result is for the operator of
arXiv:2407.19181v2, Eq. (67), with the chain orientation of `chainKet`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Band

variable {s : Bool} {t a b c d e f m : ℕ} {T : CalibrationNode → Fin 9 → ℚ}

/-- **The exact characteristic polynomial from fixed local data.** The
formula uses a table of `4m` polynomials and an order-four determinant. -/
theorem IsCalibration.charpoly (hT : IsCalibration s T) (h0 : a * b * c = 0)
    (hn : chainLength d e f + 1 = m + 4) (t : ℕ) :
    (sectorCasimir (label (quanta a b c d e f) s t)).charpoly =
      Polynomial.map (algebraMap ℚ ℂ)
        (spectralDet hn Polynomial.C Polynomial.X
          (bandMatrix (fromSmallSectors T) t a b c d e f)) := by
  have hA := hT.all_sectors t d e f h0
  rw [hA.charpoly h0, Matrix.charpoly_map,
    hA.outer.charpoly hn (by decide) (by decide)]

/-- **Pointwise spectral calculation using a linear-length table.**
At an arbitrary complex number the table contains scalars only. The number
of products with previously computed entries is at most `32n` in dimension
`n`, in addition to pivot scaling, the pivot product and the final fixed-size
determinant. This is an arithmetic count with each table entry formed once. -/
theorem IsCalibration.eval_charpoly (hT : IsCalibration s T) (h0 : a * b * c = 0)
    (hn : chainLength d e f + 1 = m + 4) (t : ℕ) (μ : ℂ) :
    Polynomial.eval μ (sectorCasimir (label (quanta a b c d e f) s t)).charpoly =
      spectralDet hn (algebraMap ℚ ℂ) μ (bandMatrix (fromSmallSectors T) t a b c d e f) ∧
    dependencyCount m 4 ≤ 32 * (chainLength d e f + 1) := by
  have hA := hT.all_sectors t d e f h0
  rw [hA.charpoly h0]
  refine ⟨hA.outer.eval_charpoly hn (by decide) (by decide) _ _, ?_⟩
  simpa only [hn, show 2 * 4 ^ 2 = (32 : ℕ) by decide] using dependencyCount_le m 4

/-- The only values carried from one row to the next fit in a window of eight
rows of length four. After the last row the same window suffices. -/
theorem casimir_history_size (m : ℕ) :
    (∀ i : Fin m, (previous (2 * 4) i).card * 4 ≤ 32) ∧
    (suffix m (2 * 4)).card * 4 ≤ 32 :=
  ⟨fun i ↦ Nat.mul_le_mul_right 4 (card_previous_le _ i),
    Nat.mul_le_mul_right 4 (card_suffix_le _ _)⟩

end LGT.SU3Vertex

end

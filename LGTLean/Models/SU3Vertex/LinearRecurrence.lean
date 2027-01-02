/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.BandCharpoly
import LGTLean.Models.SU3Vertex.SmallSectorFormula
import LGTLean.Net.Krylov.TableSize

/-!
# The characteristic polynomial of the seventh Casimir operator by a linear recurrence

The kets `chainKet s t a b c d e f i`, `0 ≤ i ≤ min d (min e f)`, of a sector of a trivalent `SU(3)`
vertex have the powers `a + i, b + i, c + i` of the links `L†₀₁, L†₁₂, L†₂₀`, the powers
`d - i, e - i, f - i` of `L†₁₀, L†₂₁, L†₀₂`, and `t` unpaired determinants of the species `s`
(`false` for `T_A†`, `true` for `T_B†`), where `a b c = 0`. We write `u_i` (`columnPowers`) for
these seven numbers. The sector has dimension `n = min d (min e f) + 1`.

The seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) acts by a rational matrix
`A`, `C_T ket_i = ∑ l, A_{li} ket_l`, with `A_{li} = 0` for `|l - i| > 4` and `A_{li} ≠ 0` for
`|l - i| = 4` (`IsCasimirBand`).

Assume `n = m + 4`. The entries of `A` on the fourth diagonal are not zero. So the first `m`
equations of `(μ - A) v = 0` determine `v` from its first four entries, and the characteristic
polynomial of `A` is, up to an explicit product of `m` entries of `A`, the determinant of the
`4 × 4` matrix of the remaining equations (`ManyBody.Band.spectralDet`). This holds for every `μ`.

The file states this for the matrices obtained from a finite table `T` of columns in sectors of
dimension at most five (`IsCalibration s T`, `SmallSectorFormula.lean`), for the operator of
arXiv:2407.19181v2, Eq. (67):

* the identity of polynomials in `μ`;
* the identity at a complex number `μ`, where the recurrence uses at most `32 n` products with
  entries computed before;
* each step uses at most eight previous rows of four entries, that is `32` numbers.

The count does not include the products with the fixed entries on the fourth diagonal, the final
determinant, and the computation of the entries of `A`.

## Main results

* `LGT.SU3Vertex.IsCalibration.charpoly`, `LGT.SU3Vertex.IsCalibration.eval_charpoly` — the two
  identities, the second with the count.
* `LGT.SU3Vertex.casimir_history_size` — the number of stored entries.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Band

variable {s : Bool} {t a b c d e f m : ℕ} {T : CalibrationNode → Fin 9 → ℚ}

/-- **The characteristic polynomial from fixed data.** In a sector of dimension `m + 4` the
characteristic polynomial of the seventh Casimir operator is given by a recurrence with `m` rows
of four polynomials and a determinant of order four, with the matrix entries computed from the
calibration table `T`. -/
theorem IsCalibration.charpoly (hT : IsCalibration s T) (h0 : a * b * c = 0)
    (hn : chainLength d e f + 1 = m + 4) (t : ℕ) :
    (sectorCasimir (label (quanta a b c d e f) s t)).charpoly =
      Polynomial.map (algebraMap ℚ ℂ)
        (spectralDet hn Polynomial.C Polynomial.X
          (bandMatrix (fromSmallSectors T) t a b c d e f)) := by
  have hA := hT.all_sectors t d e f h0
  rw [hA.charpoly h0, Matrix.charpoly_map,
    hA.outer.charpoly hn (by decide) (by decide)]

/-- **Evaluation at a complex number.** The value of the characteristic polynomial at `μ` is given
by the same recurrence with scalars. In dimension `n = m + 4` the number of products with
previously computed entries is at most `32 n`. Products with the pivots and the determinant of
order four are not counted. -/
theorem IsCalibration.eval_charpoly (hT : IsCalibration s T) (h0 : a * b * c = 0)
    (hn : chainLength d e f + 1 = m + 4) (t : ℕ) (μ : ℂ) :
    Polynomial.eval μ (sectorCasimir (label (quanta a b c d e f) s t)).charpoly =
      spectralDet hn (algebraMap ℚ ℂ) μ (bandMatrix (fromSmallSectors T) t a b c d e f) ∧
    dependencyCount m 4 ≤ 32 * (chainLength d e f + 1) := by
  have hA := hT.all_sectors t d e f h0
  rw [hA.charpoly h0]
  refine ⟨hA.outer.eval_charpoly hn (by decide) (by decide) _ _, ?_⟩
  simpa only [hn, show 2 * 4 ^ 2 = (32 : ℕ) by decide] using dependencyCount_le m 4

/-- Each row of the recurrence uses at most `32` previously computed numbers, eight rows of four
entries, and so does the final matrix of order four. -/
theorem casimir_history_size (m : ℕ) :
    (∀ i : Fin m, (previous (2 * 4) i).card * 4 ≤ 32) ∧
    (suffix m (2 * 4)).card * 4 ≤ 32 :=
  ⟨fun i ↦ Nat.mul_le_mul_right 4 (card_previous_le _ i),
    Nat.mul_le_mul_right 4 (card_suffix_le _ _)⟩

end LGT.SU3Vertex

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.SegmentBounds
import LGTLean.Net.LogConcavity.Window

/-!
# One interval of rows for a whole window of coordinates

Let `D : RatioData n` consist of sequences `X, Y, p, q`, positive except for `X 0 = Y (n+1) = 0`,
with `16 X (i+1) q i ≤ p (i+1) p i` and `16 Y (i+1) p (i+1) ≤ q i q (i+1)`, and consider the system

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`,  `0 ≤ i ≤ n`.

Let `z 0, …, z (n+1)` be a positive solution (`D.Fits z`). To approximate `z`, up to a common
factor, at the sites within distance `w` of a site `m ≤ n + 1`, solve the system restricted to the
rows within distance `w + k` of row `min m n`. This local system has at most `2 (w + k) + 2`
unknowns, and its kernel vector is `D.localVector m w k`. All ratios needed are then at distance at
least `k` from the cuts, and with `ε = 7^(-k-1)`

  `|(z m / y m) * y j / z j - 1| ≤ exp (w ε) - 1`,  `y = D.localVector m w k`,

for every site `j` of the window. The site `m = n + 1`, which is not the index of a row, is allowed.

## Main definitions

* `ManyBody.FourTerm.RatioData.localVector`: the kernel vector of the local system.

## Main results

* `ManyBody.FourTerm.RatioData.Fits.local_edge`: the error of each ratio.
* `ManyBody.FourTerm.RatioData.Fits.local_distortion`: the error after normalization at `m`.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n i : ℕ} (D : RatioData n) (m w k : ℕ)

/-- The first row of the local system: `min m n - (w + k)`, or zero. -/
def firstRow (n m w k : ℕ) := min m n - (w + k)

/-- The difference of the last and the first row of the local system. -/
def spanRows (n m w k : ℕ) := min n (min m n + (w + k)) - firstRow n m w k

/-- The local system has at most `min (n + 2) (2 (w + k) + 2)` unknowns. -/
theorem spanRows_le (n m w k : ℕ) :
    spanRows n m w k + 2 ≤ min (n + 2) (2 * (w + k) + 2) := by
  unfold spanRows firstRow
  omega

/-- The rows of the local system are rows of the full one. -/
theorem segment_le (n m w k : ℕ) : firstRow n m w k + spanRows n m w k ≤ n := by
  unfold spanRows firstRow
  omega

/-- The kernel vector of the system restricted to the rows within distance `w + k` of `min m n`,
indexed by the sites of the full system. -/
def localVector := D.part _ _ (segment_le n m w k)

/-- The local kernel vector is positive at the sites up to `m + w`. -/
theorem local_pos (hi : i ≤ n + 1) (hil : i ≤ m + w) :
    0 < D.localVector m w k i := by
  apply part_pos
  unfold spanRows firstRow
  omega

variable {D} {z : ℕ → ℝ} (h : D.Fits z)

include h

/-- For rows `i` with `m - w ≤ i ≤ m + w`, the ratio of the coordinates `i + 1` and `i` of the
local vector agrees with that of `z` up to a factor between `exp (-7^(-k-1))` and
`exp (7^(-k-1))`. -/
theorem Fits.local_edge (hi : i ≤ n) (hil : i ≤ m + w) (hir : m ≤ i + w) :
    Edge (precision k) z (D.localVector m w k) i := by
  apply h.edge
  constructor <;> simp only [spanRows, firstRow] <;> omega

/-- After matching the two vectors at `m`, the local vector approximates `z` at every site within
distance `w` with relative error at most `exp (w * 7^(-k-1)) - 1`. -/
theorem Fits.local_distortion (hm : m ≤ n + 1) {j : Fin (n + 2)}
    (hj : j ∈ window (n + 1) m w) :
    |scaleRatio z (D.localVector m w k) m j - 1| ≤ Real.exp (w * precision k) - 1 :=
  window_scale hm hj (precision_pos k).le h.pos
    (fun _ hi hl _ ↦ D.local_pos m w k hi hl) (fun _ hi ↦ h.local_edge m w k (by omega))

end RatioData

end ManyBody.FourTerm

end

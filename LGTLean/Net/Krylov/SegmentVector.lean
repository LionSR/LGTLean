/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.SegmentBounds
import LGTLean.Net.LogConcavity.Window

/-!
# A common segment for an entire coefficient window

Keep a radius w and solve on a segment of up to 2(w+k)+2
coefficients. A margin of k rows protects every requested ratio
simultaneously. The center may be the last ket.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n i : ℕ} (D : RatioData n) (m w k : ℕ)

/-- Index of the first retained equation in the local solve. -/
def firstRow (n m w k : ℕ) := min m n - (w + k)

/-- Index difference between the last and first equations. -/
def spanRows (n m w k : ℕ) := min n (min m n + (w + k)) - firstRow n m w k

theorem spanRows_le (n m w k : ℕ) :
    spanRows n m w k + 2 ≤ min (n + 2) (2 * (w + k) + 2) := by
  unfold spanRows firstRow
  omega

theorem segment_le (n m w k : ℕ) : firstRow n m w k + spanRows n m w k ≤ n := by
  unfold spanRows firstRow
  omega

/-- Exact segment vector, with indices offset to match the original chain. -/
def localVector := D.part _ _ (segment_le n m w k)

theorem local_pos (hi : i ≤ n + 1) (hil : i ≤ m + w) :
    0 < D.localVector m w k i := by
  apply part_pos
  unfold spanRows firstRow
  omega

variable {D} {z : ℕ → ℝ} (h : D.Fits z)

include h

theorem Fits.local_edge (hi : i ≤ n) (hil : i ≤ m + w) (hir : m ≤ i + w) :
    Edge (precision k) z (D.localVector m w k) i := by
  apply h.edge
  constructor <;> simp only [spanRows, firstRow] <;> omega

/-- The unknown overall factor cancels in comparisons after matching
at the center. -/
theorem Fits.local_distortion (hm : m ≤ n + 1) {j : Fin (n + 2)}
    (hj : j ∈ window (n + 1) m w) :
    |scaleRatio z (D.localVector m w k) m j - 1| ≤ Real.exp (w * precision k) - 1 :=
  window_scale hm hj (precision_pos k).le h.pos
    (fun _ hi hl _ ↦ D.local_pos m w k hi hl) (fun _ hi ↦ h.local_edge m w k (by omega))

end RatioData

end ManyBody.FourTerm

end

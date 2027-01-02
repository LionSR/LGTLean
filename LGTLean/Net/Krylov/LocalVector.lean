/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.LocalTest

/-!
# End-to-end selection of a local coefficient vector

The initial tests use a logarithmic margin to locate a peak.
One final segment with the specified output radius and its own
margin gives all retained coordinates. The reference vector and
its true maximum are absent from the computation.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n : ℕ} (D : RatioData n) (w : ℕ) (δ : ℝ)

/-- Modes enter the proof only. -/
def selected := window (n + 1) D.seek (w + 1)

/-- A vector on the retained window, up to an overall scale. -/
def compactVector := D.localVector D.seek (w + 1) (padding (w + 1) δ)

/-- Each comparison needs at most this many sites. -/
def comparisonSize (n : ℕ) := min (n + 2) (2 * Nat.clog 7 (n + 1) + 2)

/-- Upper bound on the sum of local system sizes, counting repeated reads. -/
def workBound (n w : ℕ) (δ : ℝ) :=
  Nat.clog 2 (n + 1) * comparisonSize n +
    min (n + 2) (2 * (w + 1 + padding (w + 1) δ) + 2)

theorem comparisonSize_le (n i : ℕ) :
    spanRows n i 0 (Nat.clog 7 (n + 1)) + 2 ≤ comparisonSize n := by
  simpa only [comparisonSize, zero_add] using spanRows_le n i 0 (Nat.clog 7 (n + 1))

theorem selected_card : (D.selected w).card ≤ min (n + 2) (2 * w + 3) := by
  rw [show 2 * w + 3 = 2 * (w + 1) + 1 by omega]
  exact window_card _ _ _

variable {D} {z : ℕ → ℝ} (h : D.Fits z)
  (hc : Curvature (n + 1) (1 / ((n + 1 : ℕ) + 2 : ℝ)) z)

include h hc

theorem Fits.seek_le : D.seek ≤ n + 1 := by
  obtain ⟨_, hm⟩ := exists_mode (n + 1) z
  exact (h.seek hc hm).1

theorem Fits.reference_pos : 0 < D.compactVector w δ D.seek :=
  D.local_pos _ _ _ (h.seek_le hc) (by omega)

theorem Fits.selected_tail :
    ∑ i ∈ (D.selected w)ᶜ, z i.val ≤
      Real.exp (-(1 / ((n + 1 : ℕ) + 2 : ℝ)) * w * (w + 1)) *
        ∑ i : Fin (n + 2), z i.val := by
  obtain ⟨_, hm⟩ := exists_mode (n + 1) z
  obtain ⟨_, hl, hr⟩ := h.seek hc hm
  exact hc.tail_near hm hl hr w

theorem Fits.selected_error (hd : 0 < δ) (hd' : δ ≤ 1)
    {i : Fin (n + 2)} (hi : i ∈ D.selected w) :
    |scaleRatio z (D.compactVector w δ) D.seek i - 1| ≤ δ / 2 :=
  (h.local_distortion D.seek (w + 1) _ (h.seek_le hc) hi).trans (padding_spec _ hd hd')

end RatioData

end ManyBody.FourTerm

end

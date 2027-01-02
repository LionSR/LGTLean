/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.LocalTest

/-!
# Approximating a positive solution near its maximum

Let `D : RatioData n` consist of sequences `X, Y, p, q`, positive except for `X 0 = Y (n+1) = 0`,
with `16 X (i+1) q i ≤ p (i+1) p i` and `16 Y (i+1) p (i+1) ≤ q i q (i+1)`, and consider the system

  `Y i Y (i-1) z (i-1) + Y i p i z i = X (i+1) q i z (i+1) + X (i+1) X (i+2) z (i+2)`,  `0 ≤ i ≤ n`.

Let `z 0, …, z (n+1)` be a positive solution (`D.Fits z`) with
`z (i+1)² ≥ exp (2 / (n+3)) z i z (i+2)`. The site `D.seek`, found by bisection with local
computations, is within distance one of every maximum of `z`. Keep the sites within distance `w + 1`
of it (`D.selected w`) and compute the kernel vector `y = D.compactVector w δ` of one further local
system. Then:

* the sites that are not kept carry at most the fraction `exp (-w (w+1) / (n+3))` of the sum of `z`;
* on the sites that are kept, `y` agrees with `z`, after matching at `D.seek`, up to a relative
  error `δ / 2`, if `0 < δ ≤ 1`.

Neither `z` nor the position of its maximum enters the computation.

## Main definitions

* `ManyBody.FourTerm.RatioData.selected`: the sites that are kept.
* `ManyBody.FourTerm.RatioData.compactVector`: the computed vector.
* `ManyBody.FourTerm.RatioData.workBound`: a bound on the sizes of all local systems.

## Main results

* `ManyBody.FourTerm.RatioData.Fits.selected_tail`: the omitted sum.
* `ManyBody.FourTerm.RatioData.Fits.selected_error`: the relative error on the window.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n : ℕ} (D : RatioData n) (w : ℕ) (δ : ℝ)

/-- The sites within distance `w + 1` of `D.seek`. -/
def selected := window (n + 1) D.seek (w + 1)

/-- The local kernel vector for the sites within distance `w + 1` of `D.seek`, with the margin that
gives relative error at most `δ / 2`. It approximates a positive solution up to a common factor. -/
def compactVector := D.localVector D.seek (w + 1) (padding (w + 1) δ)

/-- A bound on the number of unknowns of the local system used in one comparison of the
bisection. -/
def comparisonSize (n : ℕ) := min (n + 2) (2 * Nat.clog 7 (n + 1) + 2)

/-- A bound on the sum of the numbers of unknowns of all local systems: those of the `⌈log₂ (n+1)⌉`
comparisons and the final one. -/
def workBound (n w : ℕ) (δ : ℝ) :=
  Nat.clog 2 (n + 1) * comparisonSize n +
    min (n + 2) (2 * (w + 1 + padding (w + 1) δ) + 2)

/-- The local system of a comparison has at most `comparisonSize n` unknowns. -/
theorem comparisonSize_le (n i : ℕ) :
    spanRows n i 0 (Nat.clog 7 (n + 1)) + 2 ≤ comparisonSize n := by
  simpa only [comparisonSize, zero_add] using spanRows_le n i 0 (Nat.clog 7 (n + 1))

/-- At most `min (n + 2) (2 w + 3)` sites are kept. -/
theorem selected_card : (D.selected w).card ≤ min (n + 2) (2 * w + 3) := by
  rw [show 2 * w + 3 = 2 * (w + 1) + 1 by omega]
  exact window_card _ _ _

variable {D} {z : ℕ → ℝ} (h : D.Fits z)
  (hc : Curvature (n + 1) (1 / ((n + 1 : ℕ) + 2 : ℝ)) z)

include h hc

/-- The site found by the bisection lies in `0, …, n + 1`. -/
theorem Fits.seek_le : D.seek ≤ n + 1 := by
  obtain ⟨_, hm⟩ := exists_mode (n + 1) z
  exact (h.seek hc hm).1

/-- The computed vector is positive at `D.seek`. -/
theorem Fits.reference_pos : 0 < D.compactVector w δ D.seek :=
  D.local_pos _ _ _ (h.seek_le hc) (by omega)

/-- The sum of `z` over the sites that are not kept is at most `exp (-w (w+1) / (n+3))` times its
total sum. -/
theorem Fits.selected_tail :
    ∑ i ∈ (D.selected w)ᶜ, z i.val ≤
      Real.exp (-(1 / ((n + 1 : ℕ) + 2 : ℝ)) * w * (w + 1)) *
        ∑ i : Fin (n + 2), z i.val := by
  obtain ⟨_, hm⟩ := exists_mode (n + 1) z
  obtain ⟨_, hl, hr⟩ := h.seek hc hm
  exact hc.tail_near hm hl hr w

/-- For `0 < δ ≤ 1`, on the sites that are kept the computed vector, matched with `z` at `D.seek`,
has relative error at most `δ / 2`. -/
theorem Fits.selected_error (hd : 0 < δ) (hd' : δ ≤ 1)
    {i : Fin (n + 2)} (hi : i ∈ D.selected w) :
    |scaleRatio z (D.compactVector w δ) D.seek i - 1| ≤ δ / 2 :=
  (h.local_distortion D.seek (w + 1) _ (h.seek_le hc) hi).trans (padding_spec _ hd hd')

end RatioData

end ManyBody.FourTerm

end

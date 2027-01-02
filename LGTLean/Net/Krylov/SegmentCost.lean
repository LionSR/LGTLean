/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.LocalVector
import LGTLean.Net.LogConcavity.SearchCost

/-!
# The sizes of the local systems used to approximate a solution

For the coefficients `D : RatioData n` of a four-term system, the approximation of a positive
solution near its maximum uses a bisection, in which each comparison needs the kernel vector of a
local system, and one final local system. This file carries out these computations while adding up
the numbers of unknowns of all local systems, including those visited repeatedly. The sum is at
most `workBound n w δ`.

Each unknown costs a bounded number of ring operations in the two passes over the rows. The sizes
of the numbers are not part of the count.

## Main definitions

* `ManyBody.FourTerm.RatioData.solve`: the computation together with its count.

## Main results

* `ManyBody.FourTerm.RatioData.solve_spec`: its results agree with `D.seek` and
  `D.compactVector w δ`, and its count is bounded.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n : ℕ} (D : RatioData n)

/-- The comparison of the coordinates `i` and `i + 1` of a local kernel vector with margin
`⌈log₇ (n+1)⌉`, and the number of unknowns of the local system. -/
def probe (i : ℕ) : Bool × ℕ :=
  let k := Nat.clog 7 (n + 1)
  let v := D.localVector i 0 k
  (decide (v i ≤ v (i + 1)), spanRows n i 0 k + 2)

/-- The site found by the bisection, the local vector around it, and the sum of the numbers of
unknowns of all local systems. -/
def solve (w : ℕ) (δ : ℝ) : ℕ × (ℕ → ℝ) × ℕ :=
  let a := scan D.probe (Nat.clog 2 (n + 1)) 0 (n + 1)
  let k := padding (w + 1) δ
  (a.1, D.localVector a.1 (w + 1) k, a.2 + (spanRows n a.1 (w + 1) k + 2))

/-- The computation returns the site `D.seek` and the vector `D.compactVector w δ`, and the local
systems have together at most `workBound n w δ` unknowns. -/
theorem solve_spec (w : ℕ) (δ : ℝ) :
    (D.solve w δ).1 = D.seek ∧ (D.solve w δ).2.1 = D.compactVector w δ ∧
    (D.solve w δ).2.2 ≤ workBound n w δ := by
  obtain ⟨he, hc⟩ := scan_spec D.probe (comparisonSize_le n) (Nat.clog 2 (n + 1)) 0 (n + 1)
  refine ⟨he, ?_, add_le_add hc (spanRows_le _ _ _ _)⟩
  dsimp only [solve]
  rw [he]
  rfl

end RatioData

end ManyBody.FourTerm

end

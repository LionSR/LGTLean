/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.LocalVector
import LGTLean.Net.LogConcavity.SearchCost

/-!
# A cost certificate for the local vector construction

Count the total number of unknowns in all the tridiagonal-width
local problems, including repeated reads. Each site uses a bounded
number of ring operations in the two continuant sweeps. Integer
bit sizes and the cost of forming physical kets are separate.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n : ℕ} (D : RatioData n)

/-- One exact comparison and the size of its local problem. -/
def probe (i : ℕ) : Bool × ℕ :=
  let k := Nat.clog 7 (n + 1)
  let v := D.localVector i 0 k
  (decide (v i ≤ v (i + 1)), spanRows n i 0 k + 2)

/-- The search, the final vector, and the sum of the local problem sizes. -/
def solve (w : ℕ) (δ : ℝ) : ℕ × (ℕ → ℝ) × ℕ :=
  let a := scan D.probe (Nat.clog 2 (n + 1)) 0 (n + 1)
  let k := padding (w + 1) δ
  (a.1, D.localVector a.1 (w + 1) k, a.2 + (spanRows n a.1 (w + 1) k + 2))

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

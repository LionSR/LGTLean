/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailDisplacements

/-!
# Checking the tail majorant

The common envelope dominates the whole family of column sums.
The variable denoting the displacement is unbounded. Only the
number of independent variables enters the check.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

-- Check chambers sequentially to limit memory used by expanded coefficients.
set_option Elab.async false
set_option maxRecDepth 4000

private theorem both (s : Bool) : tail.input (residual .both s) = true := by
  cases s <;> decide +kernel

private theorem last (s : Bool) : tail.input (residual .last s) = true := by
  cases s <;> decide +kernel

private theorem first (s : Bool) : tail.input (residual .first s) = true := by
  cases s <;> decide +kernel

/-- Uniform over real displacements, including the last column. -/
theorem tail_bound (c : Chamber) (s : Bool) {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ z 5 + 2) :
    massAt c s z r ≤ (envelope c).value z := by
  refine bound_of_input c s hz ?_ hr hr'
  cases c
  · exact both s
  · exact last s
  · exact first s

end LGT.SU3Vertex.LoopChart.Shooting

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactCircuits

/-!
# Size checks for the six polynomial comparisons in the shooting argument

The simplicity of the spectrum of the seventh Casimir operator of a trivalent `SU(3)` vertex is
reduced to polynomial inequalities `upper c s ≤ lower c s` in seven nonnegative real variables
(`ContactCircuits.lean`). There is one for each of the three chambers `c` of sorted link numbers
(`Chamber`: `both`, `last`, `first`) and each of the two five-diagonal factors `s` of the
operator. The polynomials are given as arithmetic circuits (`Circuit 7`): sums and products of
natural numbers and of input expressions, which may contain subtractions.

The inequalities are proved by comparing the coefficients of polynomials. The Lean kernel carries
this out on natural numbers in which the coefficients are packed as digits
(`Net/PolynomialCertificate`).

This method requires that every input expression has nonnegative coefficients and degree at most
six, that the outputs have degree at most thirteen, and that the coefficients of all expressions
are below fixed powers of two, so that no carries occur between digits. The Boolean function
`Circuit.ready` tests this for the packing parameters `plan` (`ShootingGrid.lean`). The file
evaluates it to `true` for all twelve circuits. The comparisons themselves are in
`ContactChecks.lean`.

## Main results

* `LGT.SU3Vertex.LoopChart.Shooting.ready_lower`, `LGT.SU3Vertex.LoopChart.Shooting.ready_upper` —
  the test succeeds for all `c` and `s`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

-- The three families share coefficients but use different substitutions.
-- Run the checks in sequence to bound peak kernel memory.
set_option Elab.async false
set_option maxRecDepth 4000

/-- The test of degrees and coefficient sizes for `lower`, chamber `both`. -/
theorem lower_both (s : Bool) : (lower .both s).ready plan = true := by
  cases s <;> decide +kernel

/-- The test of degrees and coefficient sizes for `upper`, chamber `both`. -/
theorem upper_both (s : Bool) : (upper .both s).ready plan = true := by
  cases s <;> decide +kernel

/-- The test of degrees and coefficient sizes for `lower`, chamber `last`. -/
theorem lower_last (s : Bool) : (lower .last s).ready plan = true := by
  cases s <;> decide +kernel

/-- The test of degrees and coefficient sizes for `upper`, chamber `last`. -/
theorem upper_last (s : Bool) : (upper .last s).ready plan = true := by
  cases s <;> decide +kernel

/-- The test of degrees and coefficient sizes for `lower`, chamber `first`. -/
theorem lower_first (s : Bool) : (lower .first s).ready plan = true := by
  cases s <;> decide +kernel

/-- The test of degrees and coefficient sizes for `upper`, chamber `first`. -/
theorem upper_first (s : Bool) : (upper .first s).ready plan = true := by
  cases s <;> decide +kernel

/-- The inputs of every circuit `lower c s` have nonnegative coefficients, and all degrees and
coefficients are within the bounds of `plan`. -/
theorem ready_lower (c : Chamber) (s : Bool) : (lower c s).ready plan = true := by
  cases c
  · exact lower_both s
  · exact lower_last s
  · exact lower_first s

/-- The inputs of every circuit `upper c s` have nonnegative coefficients, and all degrees and
coefficients are within the bounds of `plan`. -/
theorem ready_upper (c : Chamber) (s : Bool) : (upper c s).ready plan = true := by
  cases c
  · exact upper_both s
  · exact upper_last s
  · exact upper_first s

end LGT.SU3Vertex.LoopChart.Shooting

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactCircuits

/-!
# Degree and size bounds for the six contact comparisons

The checks here include every subtraction within the input factors.
They also certify the bit bounds on the two outputs.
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

theorem lower_both (s : Bool) : (lower .both s).ready plan = true := by
  cases s <;> decide +kernel

theorem upper_both (s : Bool) : (upper .both s).ready plan = true := by
  cases s <;> decide +kernel

theorem lower_last (s : Bool) : (lower .last s).ready plan = true := by
  cases s <;> decide +kernel

theorem upper_last (s : Bool) : (upper .last s).ready plan = true := by
  cases s <;> decide +kernel

theorem lower_first (s : Bool) : (lower .first s).ready plan = true := by
  cases s <;> decide +kernel

theorem upper_first (s : Bool) : (upper .first s).ready plan = true := by
  cases s <;> decide +kernel

theorem ready_lower (c : Chamber) (s : Bool) : (lower c s).ready plan = true := by
  cases c
  · exact lower_both s
  · exact lower_last s
  · exact lower_first s

theorem ready_upper (c : Chamber) (s : Bool) : (upper c s).ready plan = true := by
  cases c
  · exact upper_both s
  · exact upper_last s
  · exact upper_first s

end LGT.SU3Vertex.LoopChart.Shooting

end

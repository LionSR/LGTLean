/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.CircuitTest
import LGTLean.Models.SU3Vertex.EntryPolynomials

/-!
# Grids for the two-factor simplicity inequalities

The bounds for a contact are degree six, and the combined
inequality has degree thirteen. The weights were found by an
integer search for sets with distinct sums of at most the
indicated degree. Their separation is verified here.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

/-- Six count parameters and the determinant multiplicity. -/
def short : Grid 7 where
  w := ![843, 3513, 128, 4098, 601, 4159, 4389]
  top := 4389
  degree := 6
  height := 37

/-- One extra variable for the displacement from the contact. -/
def tail : Grid 8 where
  w := ![2648, 12175, 1000, 11427, 1936, 10522, 2531, 13348]
  top := 13348
  degree := 6
  height := 37

/-- The output uses 3,803,775 slots in place of `14^7 = 105,413,504`.
The weights lift a degree-six grid modulo 31,961. The residues
are at most 4,959. Only the final products need the large grid. -/
def plan : Plan 7 where
  small := short
  large := ⟨![292598, 291656, 260172, 256417, 206, 512, 4959], 292598, 13, 63⟩
  period := 31961
  levels := 6

theorem plan_good : plan.good = true := by decide +kernel

theorem short_good : short.good = true := (Plan.grids plan_good).1

theorem tail_good : tail.good = true := by decide +kernel

end LGT.SU3Vertex.LoopChart.Shooting

end

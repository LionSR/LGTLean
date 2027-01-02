/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicFirst
import LGTLean.Models.SU3Vertex.CubicSecond

/-!
# Strict total positivity of determinant creation

For the stronger form of the seventh Casimir problem in
`docs/conjectures/seventh_casimir.md` (motivation, arXiv:2407.19181v2,
lines 883–885), both factors of the creation matrix are strictly totally
positive. Hence so is their product. The proof holds for every nonnegative
real choice of the four excesses and the baryon magnitude.
-/

open Matrix ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) {t : ℝ}

theorem first_strictlyTotallyPos (ht : 0 ≤ t) : (s.first n t).IsStrictlyTotallyPos :=
  s.first_pos_of_entries n ht (s.partner_pos n ht) (s.first_pos n ht)

theorem second_strictlyTotallyPos (ht : 0 ≤ t) : (s.second n t).IsStrictlyTotallyPos :=
  s.second_pos_of_entries n ht (s.partner_pos (n + 1) ht) (s.second_pos n ht)

/-- Every minor in the chosen order is positive. -/
theorem creation_strictlyTotallyPos (ht : 0 ≤ t) :
    (s.creation n t).IsStrictlyTotallyPos :=
  s.creation_pos_of_entries n ht (s.partner_pos n ht) (s.partner_pos (n + 1) ht)
    (s.first_pos n ht) (s.second_pos n ht)

end LGT.SU3Vertex.Excess

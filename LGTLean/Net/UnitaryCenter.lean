/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The centre of the unitary group

The matrix `-1` belongs to the centre of the unitary group `U(n)` of complex matrices. The rest of
the centre is not determined here.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `-1` belongs to the centre of the unitary group. -/
theorem neg_one_mem_center_unitaryGroup :
    (-1 : unitaryGroup n ℂ) ∈ Subgroup.center (unitaryGroup n ℂ) :=
  Subgroup.mem_center_iff.2 fun g ↦ by rw [mul_neg_one, neg_one_mul]

end Matrix

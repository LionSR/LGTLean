/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Nat.Choose.Basic

/-!
# Integer weights of neutral defect patterns

The same weights occur in the abelian spectral multiplicities
and in the nonabelian pinned-state probabilities. Keep this file
light so the integer algorithm needs no Hilbert space imports.

This belongs with measurement statistics in QICLean.
-/

namespace ManyBody.Syndrome

/-- Weight of a fixed pattern with one global constraint.
For odd k, the subtraction is exact, including at q = 1. -/
def pattern (q k : ℕ) : ℕ :=
  if k % 2 = 0 then (q - 1) ^ k + (q - 1) else (q - 1) ^ k - (q - 1)

/-- Number for one type of excitation with `k` occupied sites out of `n`. -/
def ways (q n k : ℕ) := n.choose k * pattern q k

end ManyBody.Syndrome

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The matrix of a uniformly controlled gate on qudits is invertible

A rotation controlled by qudits of dimensions `d_1, …, d_k` is decomposed in arXiv:2506.10945 into
rotations by angles `β`. The angle applied for the control word `b` is `θ_b = Σ_g M_{b g} β_g` with
```
M_{b g} = Π_l (-1)^{f(b_l, g_l)},   f(b, g) = 1 if 0 < b ≤ g, and 0 otherwise
```
(equation `eq:qudit-beta-matrix`). For the set of all control words, `ℤ_{d_1} × ⋯ × ℤ_{d_k}`, the
source says: "we conjecture our particular implementation yields an invertible `M`"
(equation `eq:conjecture`).
-/

namespace LGTComparator.UniformControl

/-- The matrix `M` of arXiv:2506.10945, `eq:qudit-beta-matrix`, with the rows and the columns
indexed by the control words. -/
def angleMatrix {k : ℕ} (d : Fin k → ℕ) : Matrix (∀ l, Fin (d l)) (∀ l, Fin (d l)) ℝ :=
  Matrix.of fun b g ↦ ∏ l, if 0 < (b l).val ∧ (b l).val ≤ (g l).val then -1 else 1

/-- **The conjecture of arXiv:2506.10945, `eq:conjecture`.** For control qudits of any dimensions
and all control words, `M` is invertible, with the rows and the columns listed in any two orders
`b` and `g`. -/
theorem angleMatrix_isUnit {k : ℕ} (d : Fin k → ℕ) {n : Type} [Fintype n] [DecidableEq n]
    (b g : n ≃ ∀ l, Fin (d l)) : IsUnit ((angleMatrix d).submatrix b g) := by
  sorry

end LGTComparator.UniformControl

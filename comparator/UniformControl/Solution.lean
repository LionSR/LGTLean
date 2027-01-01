/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PlaquetteCircuit.UniformControl

/-!
# The matrix of a uniformly controlled gate on qudits is invertible: proof

The definitions and the statement repeat those of `Challenge.lean`; the proof is
`LGT.isUnit_uniformControl_submatrix`.
-/

namespace LGTComparator.UniformControl

/-- The matrix `M` of arXiv:2506.10945, `eq:qudit-beta-matrix`, with the rows and the columns
indexed by the control words. -/
def angleMatrix {k : ℕ} (d : Fin k → ℕ) : Matrix (∀ l, Fin (d l)) (∀ l, Fin (d l)) ℝ :=
  Matrix.of fun b g ↦ ∏ l, if 0 < (b l).val ∧ (b l).val ≤ (g l).val then -1 else 1

theorem angleMatrix_eq {k : ℕ} (d : Fin k → ℕ) : angleMatrix d = LGT.uniformControl d := by
  ext b g
  simp only [angleMatrix, LGT.uniformControl, LGT.digitSign, Matrix.of_apply, Fin.val_fin_le]

/-- **The conjecture of arXiv:2506.10945, `eq:conjecture`.** For control qudits of any dimensions
and all control words, `M` is invertible, with the rows and the columns listed in any two orders
`b` and `g`. -/
theorem angleMatrix_isUnit {k : ℕ} (d : Fin k → ℕ) {n : Type} [Fintype n] [DecidableEq n]
    (b g : n ≃ ∀ l, Fin (d l)) : IsUnit ((angleMatrix d).submatrix b g) := by
  rw [angleMatrix_eq]
  exact LGT.isUnit_uniformControl_submatrix d b g

end LGTComparator.UniformControl

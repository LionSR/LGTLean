/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Rest mass polynomial of a three-colour glueball for negative coupling

The even sector has the coefficient `massCoefficientThree`. In
`ThresholdThree` this sector is compared with the odd one at either sign.
-/

noncomputable section

namespace LGT.YangMills

/-- The coefficient of `x² / a` at the bottom of the band. -/
def massCoefficientThree (D : ℕ) : ℝ := 13 / 40 - 2 * (8 * D - 12) * (11 / 612)

theorem massCoefficientThree_square : massCoefficientThree 2 = 1109 / 6120 := by
  norm_num [massCoefficientThree]

theorem massCoefficientThree_cubic : massCoefficientThree 3 = -(217 / 2040) := by
  norm_num [massCoefficientThree]

/-- Energy relative to the vacuum through the quadratic term, for a
coefficient `-x` on every square. -/
def massThree (D : ℕ) (a x : ℝ) : ℝ :=
  a * (16 / 3) - x + massCoefficientThree D * (x ^ 2 / a)

end LGT.YangMills

end

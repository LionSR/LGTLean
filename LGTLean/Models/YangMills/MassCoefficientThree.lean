/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# The rest energy of an `SU(3)` glueball for a negative coupling

For `SU(3)` on the lattice `ℤ^D` with the Hamiltonian `a ∑_e E_e² - x ∑_p (tr U_p + h.c.)`, `x ≥ 0`,
the energy above the vacuum of a glueball at rest, through the second order in `x`, is

  `massThree D a x = 16 a / 3 - x + c_D x² / a`,  `c_D = 13/40 - 2 (8 D - 12) · 11/612`.

The coefficient `c_D` is `LGT.YangMills.massCoefficientThree D`: `1109/6120` for `D = 2` and
`-217/2040` for `D = 3`. This file only defines these polynomials. The state is even under reversal
of the orientation of the plaquettes; the comparison with the odd states is in
`ThresholdThree.lean`.
-/

noncomputable section

namespace LGT.YangMills

/-- The coefficient `13/40 - 2 (8 D - 12) · 11/612` of `x² / a` in the energy of the even glueball
at rest. -/
def massCoefficientThree (D : ℕ) : ℝ := 13 / 40 - 2 * (8 * D - 12) * (11 / 612)

theorem massCoefficientThree_square : massCoefficientThree 2 = 1109 / 6120 := by
  norm_num [massCoefficientThree]

theorem massCoefficientThree_cubic : massCoefficientThree 3 = -(217 / 2040) := by
  norm_num [massCoefficientThree]

/-- The energy `16 a / 3 - x + c_D x² / a` of the even glueball at rest above the vacuum, through
the second order in the coupling `-x` of the plaquettes. -/
def massThree (D : ℕ) (a x : ℝ) : ℝ :=
  a * (16 / 3) - x + massCoefficientThree D * (x ^ 2 / a)

end LGT.YangMills

end

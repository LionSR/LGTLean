/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LoopCoefficients
import LGTLean.Models.YangMills.OrientedGeometry
import LGTLean.Models.YangMills.PlaquettePotential
import LGTLean.Realization.SpecialUnitaryGap

/-!
# Exchange coefficients of two oriented squares

In the second order of perturbation theory for one glueball of `SU(N)`, two oriented squares `i, j`
on different plaquettes with a common link contribute a matrix element that depends only on whether
they traverse the link in the same or in opposite directions. Let `C = (N² - 1) / (2 N)` be the
electric energy of the defining representation. In units of the inverse electric coupling, and after
subtraction of the value for squares without a common link, the coefficient is

* `1 / (4 C (4 N² - 9))` for equal directions (`LGT.YangMills.parallelExchange`),
* `1 / (4 C (2 N² - 1))` for opposite directions (`LGT.YangMills.oppositeExchange`).

`LGT.YangMills.squareExchange` is the sum of these numbers over the common links. That they are the
values of the electric resolvent on the states of two loops is proved in
`Examples/GlueballExchange`. The file also records that reversing a square reverses its steps and
its direction on every link.
-/

noncomputable section

namespace LGT.YangMills

open LGT.RepFunctions

variable {L D : ℕ}

/-- The steps of the reversed square are the reversed steps of the square. -/
theorem orientedSteps_flipDir (i : PlaquetteIndex L D × Bool) :
    orientedSteps (flipDir i).1 (flipDir i).2 = reverseSteps (orientedSteps i.1 i.2) := by
  cases h : i.2 <;> simp [flipDir, h, orientedSteps, reverseSteps_reverseSteps]

/-- The reversed square traverses each of its links in the opposite direction. -/
theorem squareDirection_flipDir [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links) :
    squareDirection (flipDir i) e = !squareDirection i e := by
  refine squareDirection_of_mem (p := (flipDir i).1) (s := (flipDir i).2) ?_
  rw [orientedSteps_flipDir, reverseSteps, List.mem_reverse]
  exact List.mem_map.2 ⟨(e, squareDirection i e), mem_squareDirection he, rfl⟩

/-- The exchange coefficient `1 / (4 C (4 N² - 9))`, `C = (N² - 1) / (2 N)`, for two squares that
traverse a common link in the same direction, relative to squares without a common link. -/
def parallelExchange (N : ℕ) : ℝ :=
  (4 * fundamentalCasimir (Fin N))⁻¹ / (4 * (N : ℝ) ^ 2 - 9)

/-- The exchange coefficient `1 / (4 C (2 N² - 1))`, `C = (N² - 1) / (2 N)`, for two squares that
traverse a common link in opposite directions, relative to squares without a common link. -/
def oppositeExchange (N : ℕ) : ℝ :=
  (4 * fundamentalCasimir (Fin N))⁻¹ / (2 * (N : ℝ) ^ 2 - 1)

/-- The sum over the common links of two oriented squares of `parallelExchange N` or
`oppositeExchange N`, according to the directions in which they are traversed. The value is
meaningful for squares on different plaquettes. -/
def squareExchange (N : ℕ) (i j : PlaquetteIndex L D × Bool) : ℝ :=
  ∑ e ∈ (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links,
    if squareDirection i e = squareDirection j e then parallelExchange N else oppositeExchange N

end LGT.YangMills

end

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
# Exchange coefficients for two oriented squares

`Examples/GlueballExchange` derives these coefficients from the resolvent
on two loops. The calculation of the matrix only needs the edge directions.
-/

noncomputable section

namespace LGT.YangMills

open LGT.RepFunctions

variable {L D : ℕ}

theorem orientedSteps_flipLoop (i : PlaquetteIndex L D × Bool) :
    orientedSteps (flipLoop i).1 (flipLoop i).2 = reverseSteps (orientedSteps i.1 i.2) := by
  cases h : i.2 <;> simp [flipLoop, h, orientedSteps, reverseSteps_reverseSteps]

theorem squareDirection_flipLoop [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links) :
    squareDirection (flipLoop i) e = !squareDirection i e := by
  refine squareDirection_of_mem (p := (flipLoop i).1) (s := (flipLoop i).2) ?_
  rw [orientedSteps_flipLoop, reverseSteps, List.mem_reverse]
  exact List.mem_map.2 ⟨(e, squareDirection i e), mem_squareDirection he, rfl⟩

/-- Excess over the vacuum denominator for two parallel traversals. -/
def parallelExchange (N : ℕ) : ℝ :=
  (4 * fundamentalCasimir (Fin N))⁻¹ / (4 * (N : ℝ) ^ 2 - 9)

/-- Excess over the vacuum denominator for two opposite traversals. -/
def oppositeExchange (N : ℕ) : ℝ :=
  (4 * fundamentalCasimir (Fin N))⁻¹ / (2 * (N : ℝ) ^ 2 - 1)

/-- The exchange coefficient is supported on common links. It will be
used only for squares with different underlying plaquettes. -/
def squareExchange (N : ℕ) (i j : PlaquetteIndex L D × Bool) : ℝ :=
  ∑ e ∈ (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links,
    if squareDirection i e = squareDirection j e then parallelExchange N else oppositeExchange N

end LGT.YangMills

end

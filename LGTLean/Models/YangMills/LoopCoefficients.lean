/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Elementary
import Mathlib.Analysis.Complex.Basic

/-!
# The coefficient of an oriented Wilson loop

In the magnetic energy `∑_p (β_p tr U_p + β̄_p tr U_p†)` the trace along a loop with an orientation
`s ∈ {false, true}` has the coefficient `β_p` for `s = false` and `β̄_p` for the reversed
orientation `s = true` (`LGT.YangMills.loopCoefficient`). Reversal of the orientation (`flipDir`)
conjugates the coefficient, and its squared modulus `|β_p|²` does not depend on the orientation.
-/

noncomputable section

namespace LGT.YangMills

variable {P : Type*}

/-- The coefficient of the oriented loop `i = (p, s)` in `∑_p (β_p tr U_p + β̄_p tr U_p†)`: `β_p`
for `s = false` and its conjugate for `s = true`. -/
def loopCoefficient (β : P → ℂ) (i : P × Bool) : ℂ :=
  if i.2 then star (β i.1) else β i.1

@[simp] theorem loopCoefficient_flipDir (β : P → ℂ) (i : P × Bool) :
    loopCoefficient β (flipDir i) = star (loopCoefficient β i) := by
  cases h : i.2 <;> simp [flipDir, loopCoefficient, h]

/-- The squared modulus of the coefficient of an oriented loop is `|β_p|²`. -/
theorem loopCoefficient_norm (β : P → ℂ) (i : P × Bool) :
    star (loopCoefficient β i) * loopCoefficient β i = ((‖β i.1‖ ^ 2 : ℝ) : ℂ) := by
  cases h : i.2 <;>
    simp [loopCoefficient, h, Complex.conj_mul', Complex.mul_conj']

end LGT.YangMills

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Orientation and complex coefficients of Wilson loops

Reversing a loop conjugates its coefficient. These conventions are shared
by the centre tests, the operator calculation and the finite matrix.
-/

noncomputable section

namespace LGT.YangMills

variable {P : Type*}

/-- Reversal acts on the orientation only. -/
def flipLoop (i : P × Bool) : P × Bool := (i.1, !i.2)

@[simp] theorem flipLoop_flipLoop (i : P × Bool) : flipLoop (flipLoop i) = i := by
  simp [flipLoop]

@[simp] theorem flipLoop_ne (i : P × Bool) : flipLoop i ≠ i := by
  obtain ⟨p, s⟩ := i
  cases s <;> simp [flipLoop]

/-- The coefficient of an oriented Wilson loop. -/
def loopCoefficient (β : P → ℂ) (i : P × Bool) : ℂ :=
  if i.2 then star (β i.1) else β i.1

@[simp] theorem loopCoefficient_flipLoop (β : P → ℂ) (i : P × Bool) :
    loopCoefficient β (flipLoop i) = star (loopCoefficient β i) := by
  cases h : i.2 <;> simp [flipLoop, loopCoefficient, h]

theorem loopCoefficient_norm (β : P → ℂ) (i : P × Bool) :
    star (loopCoefficient β i) * loopCoefficient β i = ((‖β i.1‖ ^ 2 : ℝ) : ℂ) := by
  cases h : i.2 <;>
    simp [loopCoefficient, h, Complex.conj_mul', Complex.mul_conj']

end LGT.YangMills

end

/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Real half-angle rotation

For any real `(a, h)` there is a unit pair `(c, s)` with `c² + s² = 1`, `h = √(a² + h²) (c² - s²)`
and `a = √(a² + h²) (2 c s)` (`LGT.QubitField.exists_rotation`).
-/

noncomputable section

namespace LGT.QubitField

/-- For all real `a` and `h` there are `c` and `s` with `c² + s² = 1`, `h = √(a² + h²) (c² - s²)`
and `a = √(a² + h²) · 2 c s`. One takes the cosine and the sine of half the argument of
`h + i a`. -/
theorem exists_rotation (a h : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
    h = √(a ^ 2 + h ^ 2) * (c ^ 2 - s ^ 2) ∧ a = √(a ^ 2 + h ^ 2) * (2 * c * s) := by
  set z : ℂ := ⟨h, a⟩ with hz
  have hn : ‖z‖ = √(a ^ 2 + h ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  refine ⟨Real.cos (z.arg / 2), Real.sin (z.arg / 2), Real.cos_sq_add_sin_sq _, ?_, ?_⟩
  · rw [← hn, ← Real.cos_two_mul', mul_div_cancel₀ _ two_ne_zero, Complex.norm_mul_cos_arg]
  · have h1 : 2 * Real.cos (z.arg / 2) * Real.sin (z.arg / 2) = Real.sin z.arg := by
      rw [mul_right_comm, ← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    rw [← hn, h1, Complex.norm_mul_sin_arg]

end LGT.QubitField

end

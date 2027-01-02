/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochNearest

/-!
# A torus momentum with nonpositive cosines

For every `L ≥ 2` the torus `(ℤ/L)^D` has a momentum `(k, …, k)` with `cos k ≤ 0`. One takes
`k = 2π ⌊L/2⌋ / L`, which is `π` for even `L`.
-/

noncomputable section

namespace LGT

/-- For `L ≥ 2` there are a real number `k` with `cos k ≤ 0` and a character `χ` of `(ℤ/L)^D` with
the value `e^{ik}` at the unit vector of every direction. -/
theorem exists_addChar_cos_nonpos {L : ℕ} (hL : 2 ≤ L) (D : ℕ) :
    ∃ k : ℝ, Real.cos k ≤ 0 ∧ ∃ χ : AddChar (Fin D → ZMod L) ℂ,
      ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * (k : ℂ)) := by
  have : NeZero L := ⟨by omega⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨2 * Real.pi * ((L / 2 : ℕ) : ℤ) / L, ?_, exists_addChar_sum _⟩
  have h2 : (L : ℝ) ≤ 4 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 4 * (L / 2))
  have h3 : 2 * ((L / 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * (L / 2) ≤ L)
  have hπ := Real.pi_pos
  refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
  · rw [le_div_iff₀ hL0, Int.cast_natCast]
    nlinarith [mul_nonneg hπ.le (sub_nonneg.2 h2)]
  · rw [div_le_iff₀ hL0, Int.cast_natCast]
    nlinarith [mul_nonneg hπ.le (sub_nonneg.2 h3), mul_pos hπ hL0]

end LGT

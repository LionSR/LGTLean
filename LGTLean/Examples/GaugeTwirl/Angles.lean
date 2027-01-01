/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaugeTwirl.Leakage
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The four sets of gauge angles do not evaluate the average over the gauge group

For the Schwinger model with four sites arXiv:2606.20242, `CTEM.tex`, replaces the integral over
the gauge group `U(1)⁴` by the average over four sets of angles (lines 377–380),
`(π/4, 3π/4, 5π/4, 7π/4)` and its cyclic shifts, after the statement that "a carefully chosen
minimal set of discrete angles is sufficient to exactly evaluate the integral" (line 334).

The amplitude which leaks at the first layer into the sector where the Gauss operators have the
values `s` is multiplied by `e^{-i s·a}`. For `s = (-2, 2, 0, 0)` this is `-1` for all four sets,
while its integral over `U(1)⁴` is `0` (`phase_sourceAngles`, `average_sourceAngles_ne_integral`).
-/

open Finset MeasureTheory

namespace LGT.GaugeTwirl

/-- The four sets of angles of the source, lines 377–380. -/
noncomputable def sourceAngles : Fin 4 → Fin 4 → ℝ :=
  ![![Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4, 7 * Real.pi / 4],
    ![3 * Real.pi / 4, 5 * Real.pi / 4, 7 * Real.pi / 4, Real.pi / 4],
    ![5 * Real.pi / 4, 7 * Real.pi / 4, Real.pi / 4, 3 * Real.pi / 4],
    ![7 * Real.pi / 4, Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4]]

/-- The point of the gauge group with the angles `a`. -/
noncomputable def ofAngles {n : ℕ} (a : Fin n → ℝ) : Angles n :=
  fun i ↦ ((a i / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- `phase` is `e^{-i s·a}`. -/
lemma phase_ofAngles {n : ℕ} (s : Fin n → ℤ) (a : Fin n → ℝ) :
    phase s (ofAngles a) = Complex.exp (-Complex.I * ∑ i, s i * a i) := by
  rw [phase, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [ofAngles, AddCircle.fourier_coe_apply]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- A sector with nearest-neighbour violation of the Gauss law. -/
def pairSector : Fin 4 → ℤ := ![-2, 2, 0, 0]

/-- **For all four sets the phase is `-1`.** -/
theorem phase_sourceAngles (j : Fin 4) : phase pairSector (ofAngles (sourceAngles j)) = -1 := by
  rw [phase_ofAngles, Fin.sum_univ_four]
  have h1 : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have h2 : Complex.exp (3 * (Real.pi * Complex.I)) = -1 := by
    have := Complex.exp_natCast_mul 3 (Real.pi * Complex.I)
    rw [Complex.exp_pi_mul_I] at this
    push_cast at this
    rw [this]; norm_num
  fin_cases j
  · refine Eq.trans (congrArg _ ?_) h1; simp [pairSector, sourceAngles]; ring
  · refine Eq.trans (congrArg _ ?_) h1; simp [pairSector, sourceAngles]; ring
  · refine Eq.trans (congrArg _ ?_) h1; simp [pairSector, sourceAngles]; ring
  · refine Eq.trans (congrArg _ ?_) h2; simp [pairSector, sourceAngles]; ring

/-- **The four sets do not evaluate the integral**: the average over them is `-1`, the integral
over the gauge group is `0`. -/
theorem average_sourceAngles_ne_integral :
    (1 / 4 : ℂ) * ∑ j, phase pairSector (ofAngles (sourceAngles j)) = -1 ∧
      ∫ x, phase pairSector x = 0 := by
  constructor
  · simp [phase_sourceAngles]
  · rw [integral_phase, ite_eq_right]
    intro h
    have := congrFun h 0
    simp [pairSector] at this

end LGT.GaugeTwirl

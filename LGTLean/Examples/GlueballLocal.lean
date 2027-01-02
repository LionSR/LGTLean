/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AntisymmetricFlux
import LGTLean.Realization.SpecialUnitaryGap

/-!
# Local coefficients of a glueball for four or more colours

In the second-order problem of `mission.yaml`, the denominators at a repeated
square are four times the differences of one-link Casimirs. The two
orientations give a two by two matrix after subtraction of the vacuum
energy. We record the local combinations for a real plaquette coefficient in
units of the inverse electric coupling. Contributions involving other
squares are separate.
The case of three colours needs a reduced resolvent on the alternating
channel, treated in `GlueballResolventThree`.
-/

open LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

/-- Two circuits in the same orientation. The alternating and symmetric
Casimirs differ by two, and each occurs once. -/
def parallelReturn (N : ℕ) : ℝ :=
  let c := fundamentalCasimir (Fin N)
  let A := antisymmetricCasimir N
  (4 * (A - c))⁻¹ + (4 * (A + 2 - c))⁻¹

/-- Two circuits in opposite orientations. The constant and adjoint
characters have energies zero and `4 N`. -/
def neutralReturn (N : ℕ) : ℝ :=
  let c := fundamentalCasimir (Fin N)
  (4 * ((N : ℝ) - c))⁻¹ - (4 * c)⁻¹

/-- Vacuum subtraction and the two return amplitudes at one square. -/
def singleSquareShift (N : ℕ) : ℝ :=
  2 * (4 * fundamentalCasimir (Fin N))⁻¹ - parallelReturn N - neutralReturn N

/-- Reversal at one square with a real coefficient. The extra term at
four colours comes from the self-dual alternating square. -/
def orientationShift (N : ℕ) : ℝ :=
  -neutralReturn N - if N = 4 then 2 / 5 else 0

variable {N : ℕ}

theorem neutralReturn_eq (hN : 2 ≤ N) :
    neutralReturn N = -(N : ℝ) / (((N : ℝ) ^ 2 - 1) * (N ^ 2 + 1)) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (0 : ℝ) < N := by linarith
  have h1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have h2 : (0 : ℝ) < (N : ℝ) ^ 2 + 1 := by positivity
  simp only [neutralReturn, fundamentalCasimir, Fintype.card_fin]
  field_simp
  ring_nf at h2 ⊢
  field_simp
  ring

theorem singleSquareShift_eq (hN : 4 ≤ N) :
    singleSquareShift N = -5 * N * ((N : ℝ) ^ 2 + 3) /
      (((N : ℝ) ^ 2 - 9) * (N ^ 2 - 1) * (N ^ 2 + 1)) := by
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (0 : ℝ) < N := by linarith
  have h1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have h2 : (0 : ℝ) < (N : ℝ) ^ 2 + 1 := by positivity
  have h3 : (0 : ℝ) < (N : ℝ) ^ 2 - 9 := by nlinarith
  have hm : (0 : ℝ) < (N : ℝ) ^ 2 - 2 * N - 3 := by nlinarith
  have hp : (0 : ℝ) < (N : ℝ) ^ 2 + 2 * N - 3 := by nlinarith
  rw [singleSquareShift, neutralReturn_eq (by omega)]
  simp only [parallelReturn, fundamentalCasimir, antisymmetricCasimir, Fintype.card_fin]
  field_simp
  ring_nf at hm hp ⊢
  field_simp [hm.ne', hp.ne']
  ring

theorem orientationShift_four : orientationShift 4 = -(98 / 255) := by
  norm_num [orientationShift, neutralReturn_eq]

theorem orientationShift_pos (hN : 5 ≤ N) : 0 < orientationShift N := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (0 : ℝ) < N := by linarith
  have h1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  rw [orientationShift, ite_eq_right (by omega), neutralReturn_eq (by omega), neg_div, neg_neg,
    sub_zero]
  positivity

end LGT.YangMills

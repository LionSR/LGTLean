/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicFactorLimit

/-!
# Positivity for an increment of the baryon magnitude

Pass from `t` to `t+1` without changing the chain length. Each row of
the transition matrix solves a quadratic equation with the transpose
of the companion. At the endpoint of the rescaled interval the coefficient
on the left of the equation is twice the square of the index difference.
This proves the first sign condition on the factors in the stronger
question of `docs/conjectures/seventh_casimir.md` (motivation,
arXiv:2407.19181v2, lines 883–885).
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

def firstCoefficient (i j : Fin (n + 1)) : ℝ :=
  let u := s.movingRatio n z
  let m := s.movingValue n 1 z j
  modeCoefficient z (s.potential n 0 z) (u + z) (s.movingValue n 0 z i)
    (2 * (z : ℝ) ^ 3 * s.bias n - 2 * u * m)
    ((u - z) * m ^ 2 - 2 * (z : ℝ) ^ 3 * s.bias n * m)

theorem continuous_firstCoefficient (i j : Fin (n + 1)) :
    Continuous (fun z ↦ s.firstCoefficient n z i j) := by
  have hi := s.continuous_movingValue n 0 i
  have hj := s.continuous_movingValue n 1 j
  have hp := s.continuous_potential n 0
  simp only [firstCoefficient, movingRatio, modeCoefficient]
  fun_prop

theorem firstCoefficient_zero (i j : Fin (n + 1)) :
    s.firstCoefficient n 0 i j = 2 * ((i.val : ℝ) - j.val) ^ 2 := by
  simp [firstCoefficient, movingRatio, modeCoefficient, movingValue_zero, potential_zero, grid]
  ring

theorem first_equation (hz : z ≠ 0) (i j : Fin (n + 1)) :
    s.firstCoefficient n z i j * s.movingFirst n z i j =
      2 * (s.movingRatio n z + z) * (z : ℝ) ^ 3 *
        ((s.movingPartner n z)ᵀ * s.movingFirst n z) i j := by
  have he := (s.first_modes n (magnitude_nonneg hz)).rescale z (s.rho n (magnitude z)) i j
  rw [s.movingFirst_eq n z hz, s.movingPartner_eq n z hz, transpose_smul, transpose_sub,
    transpose_smul, diagonal_transpose]
  simp only [firstCoefficient, s.movingRatio_eq n z hz, s.potential_base n z hz,
    s.movingValue_eq n 1 z zero_le_one hz, s.movingValue_eq n 0 z le_rfl hz, add_zero]
  unfold modeCoefficient firstSlope firstConstant at he
  unfold modeCoefficient
  linear_combination he

theorem movingFirst_pos (hz : z ≠ 0) : ∀ i j, 0 < s.movingFirst n z i j := by
  refine continue_columns 0 (fun u ↦ (s.movingPartner n u)ᵀ) (s.movingFirst n)
    (fun u ↦ 2 * (s.movingRatio n u + u) * (u : ℝ) ^ 3) (s.firstCoefficient n)
    (s.continuous_movingPartner n).matrix_transpose (s.continuous_movingFirst n)
    (by unfold movingRatio; fun_prop) (s.continuous_firstCoefficient n) (by simp) ?_
    (fun u hu i j hij ↦ s.movingPartner_pos n u hu j i (Ne.symm hij))
    (s.movingFirst_nonzero n) ?_ (s.first_equation n) z hz
  · intro i j
    rw [s.movingFirst_zero, s.firstCoefficient_zero]
    by_cases h : i = j
    · subst j
      simp
    have hn : (i.val : ℝ) ≠ j.val := by exact_mod_cast (show i.val ≠ j.val from mt Fin.ext h)
    rw [Matrix.one_apply_ne h]
    exact ⟨le_rfl, fun _ ↦ mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))⟩
  · intro u hu
    have hu' := parameter_pos hu
    rw [s.movingRatio_eq n u hu]
    have hp := s.ratioGap_pos n (magnitude_nonneg hu)
    positivity

/-- All entries are positive for the first factor of the determinant pair. -/
theorem first_pos {t : ℝ} (ht : 0 ≤ t) (i j : Fin (n + 1)) : 0 < s.first n t i j := by
  obtain ⟨u, hu, rfl⟩ := exists_parameter ht
  have he := s.movingFirst_pos n u hu j i
  rwa [s.movingFirst_eq n u hu, transpose_apply] at he

end LGT.SU3Vertex.Excess

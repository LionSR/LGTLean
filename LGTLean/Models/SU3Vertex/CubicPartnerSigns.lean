/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicCommutatorLimit
import LGTLean.Models.SU3Vertex.CubicCuts
import LGTLean.Net.CommutingPencil.Continuation

/-!
# Strict off-diagonal positivity of the cubic companion

In the double commutator of arXiv:2110.03521v1, equation (51b), diagonalise
the cubic and subtract a diagonal from the companion as in
`CubicCommutatorLimit.lean`. On the rescaled interval the coefficient
multiplying the entry in row `i` and column `j` tends to `(i-j)²-1`.
It is therefore strictly positive at every initial off-diagonal zero.
The quadratic equation excludes a negative minimum near the starting
point. Away from this point any zero on the boundary of the positive
orthant would contradict the absence of an invariant set of modes.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

/-- The coefficient of the companion in the double commutator, multiplied
by `z⁴`. -/
def movingCoefficient : ℝ :=
  ((z : ℝ) ^ 2 * (s.linA n - s.linB n) + s.potential n 0 z) ^ 2 -
    (z : ℝ) ^ 2 * s.movingRatio n z ^ 2 / 2 -
    4 * (z : ℝ) ^ 4 * (s.edge n 0).C + 5 * (z : ℝ) ^ 4 / 4

theorem movingCoefficient_eq (hz : z ≠ 0) :
    s.movingCoefficient n z = (z : ℝ) ^ 4 * (s.edge n (magnitude z)).a := by
  rw [movingCoefficient, s.potential_base n z hz, s.movingRatio_eq n z hz, Sextic.a]
  simp only [edge]
  ring

/-- After removal of the square of the cubic. -/
def squareCoefficient (i j : Fin (n + 1)) : ℝ :=
  s.potential n 0 z * ((s.movingValue n 0 z i - s.movingValue n 0 z j) ^ 2 -
    s.movingCoefficient n z) -
  6 * (z : ℝ) ^ 2 * (s.movingValue n 0 z i ^ 2 + s.movingValue n 0 z j ^ 2)

theorem continuous_squareCoefficient (i j : Fin (n + 1)) :
    Continuous (fun z ↦ s.squareCoefficient n z i j) := by
  have hi := s.continuous_movingValue n 0 i
  have hj := s.continuous_movingValue n 0 j
  have hc : Continuous (s.movingCoefficient n) := by
    unfold movingCoefficient movingRatio potential
    fun_prop
  have hp := s.continuous_potential n 0
  unfold squareCoefficient
  fun_prop

theorem squareCoefficient_zero (i j : Fin (n + 1)) :
    s.squareCoefficient n 0 i j = ((i.val : ℝ) - j.val) ^ 2 - 1 := by
  simp [squareCoefficient, movingCoefficient, movingValue_zero, potential_zero, grid]
  ring

/-- The factor on the quadratic term vanishes to third order. -/
theorem square_equation (hz : z ≠ 0) (i j : Fin (n + 1)) (hij : i ≠ j) :
    s.squareCoefficient n z i j * s.movingPartner n z i j =
      6 * (z : ℝ) ^ 3 * (s.movingPartner n z * s.movingPartner n z) i j := by
  have he := (s.diagonal_pair n (magnitude_nonneg hz)).offDiag hij
  rw [squareCoefficient, s.potential_base n z hz, s.movingCoefficient_eq n z hz,
    s.movingValue_eq n 0 z le_rfl hz i, s.movingValue_eq n 0 z le_rfl hz j, add_zero,
    s.movingPartner_eq n z hz]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_apply,
    Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ hij, smul_eq_mul]
  linear_combination (z : ℝ) ^ 9 * (s.rho n (magnitude z)) ^ 2 * he

theorem movingPartner_pos (hz : z ≠ 0) :
    ∀ i j, i ≠ j → 0 < s.movingPartner n z i j := by
  refine continue_square 0 (s.movingPartner n) (fun u ↦ 6 * (u : ℝ) ^ 3)
    (s.squareCoefficient n) (s.continuous_movingPartner n) (by fun_prop)
    (s.continuous_squareCoefficient n) (by simp) ?_ ?_ ?_ (s.square_equation n) z hz
  · intro i j hij
    obtain ⟨h, h'⟩ := s.movingPartner_initial n i j hij
    exact ⟨h, fun he ↦ by rw [s.squareCoefficient_zero]; exact sub_pos.mpr (h' he)⟩
  · intro u hu h i j hij
    have hc := mul_pos (pow_pos (parameter_pos hu) 3) (s.rho_pos n (magnitude_nonneg hu))
    rw [s.movingPartner_offDiag n u hu hij]
    apply mul_pos hc
    apply s.partner_pos_of_nonneg n (magnitude_nonneg hu) _ i j hij
    intro k l hkl
    have he := h k l hkl
    rw [s.movingPartner_offDiag n u hu hkl] at he
    exact nonneg_of_mul_nonneg_right he hc
  · intro u hu
    exact (mul_pos (by norm_num) (pow_pos (parameter_pos hu) 3)).le

/-- In the ordered cubic basis every off-diagonal entry of the companion
is positive, including for zero baryon magnitude. -/
theorem partner_pos {t : ℝ} (ht : 0 ≤ t) (i j : Fin (n + 1)) (hij : i ≠ j) :
    0 < s.partner n t i j := by
  obtain ⟨u, hu, rfl⟩ := exists_parameter ht
  have he := s.movingPartner_pos n u hu i j hij
  rw [s.movingPartner_offDiag n u hu hij] at he
  exact pos_of_mul_pos_right he (mul_pos (pow_pos (parameter_pos hu) 3) (s.rho_pos n ht)).le

end LGT.SU3Vertex.Excess

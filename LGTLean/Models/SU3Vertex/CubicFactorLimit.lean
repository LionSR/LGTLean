/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicPartnerSigns
import LGTLean.Models.SU3Vertex.CubicTransfer
import LGTLean.Net.CommutingPencil.RescaledModes

/-!
# The two factors at infinite baryon magnitude

The first factor tends to the identity and the second tends to the sum
of two inclusions. At a positive value of the parameter neither factor
has a zero column in its spectral equation. These facts will be used to
prove the strong form of the seventh Casimir conjecture in
`docs/conjectures/seventh_casimir.md` (motivation, arXiv:2407.19181v2,
lines 883–885).
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

/-- The transpose is used so that the spectral equation acts on columns. -/
def movingFirst : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (coordinates (s.movingBasis n 1 z) (s.movingBasis n 0 z) 1)ᵀ

def movingSecond : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  coordinates (s.movingBasis (n + 1) 0 z) (s.movingBasis n 1 z) (pairInclusion n)

theorem continuous_movingFirst : Continuous (s.movingFirst n) :=
  ((s.continuous_movingBasis_inv n 1 zero_le_one).matrix_mul
    (continuous_const.matrix_mul (s.continuous_movingBasis n 0 le_rfl))).matrix_transpose

theorem continuous_movingSecond : Continuous (s.movingSecond n) :=
  (s.continuous_movingBasis_inv (n + 1) 0 le_rfl).matrix_mul
    (continuous_const.matrix_mul (s.continuous_movingBasis n 1 zero_le_one))

theorem movingFirst_zero : s.movingFirst n 0 = 1 := by
  simp [movingFirst, movingBasis_zero, coordinates_apply]

theorem movingSecond_zero : s.movingSecond n 0 = pairInclusion n := by
  simp [movingSecond, movingBasis_zero, coordinates_apply]

theorem movingFirst_eq (hz : z ≠ 0) : s.movingFirst n z = (s.first n (magnitude z))ᵀ := by
  rw [movingFirst, s.movingBasis_eq n 0 z le_rfl hz, s.movingBasis_eq n 1 z zero_le_one hz,
    add_zero, first]

theorem movingSecond_eq (hz : z ≠ 0) : s.movingSecond n z = s.second n (magnitude z) := by
  rw [movingSecond, s.movingBasis_eq (n + 1) 0 z le_rfl hz,
    s.movingBasis_eq n 1 z zero_le_one hz, add_zero, second]

theorem movingFirst_nonzero (hz : z ≠ 0) (j : Fin (n + 1)) :
    ∃ i, s.movingFirst n z i j ≠ 0 := by
  have ht := magnitude_nonneg hz
  have hv := s.basis_isUnit n zero_le_one (s.rho_pos n (show 0 ≤ magnitude z + 1 by linarith))
  have hw := s.basis_isUnit n zero_le_one (s.rho_pos n ht)
  rw [s.movingFirst_eq n z hz]
  have hu : IsUnit (s.first n (magnitude z)) := by
    rw [first, coordinates_apply, one_mul]
    exact (isUnit_nonsing_inv_iff.mpr hv).mul hw
  exact Function.ne_iff.mp ((linearIndependent_row_iff_isUnit.mpr hu).ne_zero j)

theorem movingSecond_nonzero (hz : z ≠ 0) (j : Fin (n + 1)) :
    ∃ i, s.movingSecond n z i j ≠ 0 := by
  let V := s.basis (n + 1) 1 (s.rho (n + 1) (magnitude z))
  let W := s.basis n 1 (s.rho n (magnitude z + 1))
  have ht := magnitude_nonneg hz
  have hv : IsUnit V := s.basis_isUnit _ zero_le_one (s.rho_pos _ ht)
  have hw (k : Fin (n + 1)) : 0 < W k j :=
    s.basis_pos n one_pos (s.rho_pos n (by linarith)) k j
  have hi : 0 < (pairInclusion n * W) j.castSucc j := by
    refine Finset.sum_pos' ?_ ⟨j, Finset.mem_univ _, ?_⟩
    · intro k _
      apply mul_nonneg _ (hw k).le
      simp only [pairInclusion, Matrix.of_apply]
      split_ifs <;> norm_num
    · apply mul_pos _ (hw j)
      simp [pairInclusion, j.castSucc_lt_succ.ne]
  have he : V * s.movingSecond n z = pairInclusion n * W := by
    rw [s.movingSecond_eq n z hz, second, coordinates_apply]
    exact mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det V).mp hv)
  by_contra! h
  rw [← he] at hi
  simp [Matrix.mul_apply, h] at hi

/-- At each zero of the sum of inclusions the product of the distances
from the two occupied diagonals is positive. -/
theorem inclusion_initial (i : Fin (n + 2)) (j : Fin (n + 1)) :
    0 ≤ pairInclusion n i j ∧ (pairInclusion n i j = 0 →
      0 < ((i.val : ℝ) - j.val) * ((i.val : ℝ) - j.val - 1)) := by
  constructor
  · simp only [pairInclusion, Matrix.of_apply]
    split_ifs <;> norm_num
  intro h
  have h₁ : i.val ≠ j.val := by
    intro he
    have e : i = j.castSucc := Fin.ext he
    simp [pairInclusion, e, j.castSucc_lt_succ.ne] at h
  have h₂ : i.val ≠ j.val + 1 := by
    intro he
    have e : i = j.succ := Fin.ext he
    simp [pairInclusion, e, j.castSucc_lt_succ.ne'] at h
  rcases lt_or_gt_of_ne h₁ with hl | hl
  · have hlt : (i.val : ℝ) < j.val := by exact_mod_cast hl
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (by linarith)
  have hgt : (j.val : ℝ) + 1 < i.val := by exact_mod_cast (show j.val + 1 < i.val by omega)
  exact mul_pos (by linarith) (by linarith)

end LGT.SU3Vertex.Excess

/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicFactorLimit

/-!
# Positivity for an increment of the chain length

The second factor of determinant creation increases the length and
decreases the baryon magnitude by one. The coefficient in its rescaled
equation tends to `(i-j)(i-j-1)`, positive away from the support of the
limiting inclusion. This is the second sign condition in the stronger
question of `docs/conjectures/seventh_casimir.md` (motivation,
arXiv:2407.19181v2, lines 883–885).
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

/-- The rescaled constant term of the identity for adjacent lengths,
with parameters belonging to the longer chain. -/
def movingConstant : ℝ :=
  let r := s.potential n 0 z
  (-(r ^ 3)) * (1 - (z : ℝ) ^ 2) / 4 -
    (z : ℝ) ^ 2 * r ^ 2 * (1 - (z : ℝ)) * (s.linA n - s.linB n) / 2 +
    (z : ℝ) ^ 3 * r * (1 - (z : ℝ)) * (s.constA n + s.constB n) +
    (z : ℝ) ^ 4 * (2 * (z : ℝ) - r) * s.q n ^ 2 / 4 -
    (z : ℝ) ^ 5 * s.q n * (s.constB n - s.constA n)

theorem potential_scale (hz : z ≠ 0) :
    s.potential n 0 z = (z : ℝ) * s.scale n (magnitude z) := by
  have hn := unitInterval.coe_ne_zero.mpr hz
  unfold potential scale magnitude
  field_simp
  ring

theorem movingConstant_eq (hz : z ≠ 0) :
    s.movingConstant n z = (z : ℝ) ^ 5 * s.mixedConst n (magnitude z) := by
  have hn := unitInterval.coe_ne_zero.mpr hz
  have he : (z : ℝ) * (magnitude z + 1) = 1 := by simp [magnitude, hn]
  have ht : 1 - (z : ℝ) = (z : ℝ) * magnitude z := by linarith
  have h₂ : 1 - (z : ℝ) ^ 2 = (z : ℝ) ^ 2 * ((magnitude z + 1) ^ 2 - 1) := by
    rw [mul_sub, ← mul_pow, he]
    ring
  simp only [movingConstant, s.potential_scale n z hz, h₂, ht, mixedConst]
  ring

def secondCoefficient (i : Fin (n + 2)) (j : Fin (n + 1)) : ℝ :=
  let r := s.potential (n + 1) 0 z
  let m := s.movingValue n 1 z j
  modeCoefficient z r r (s.movingValue (n + 1) 0 z i)
    ((z : ℝ) ^ 3 * s.mixedLeft (n + 1) - 2 * (r + z) * m)
    ((r + 2 * (z : ℝ)) * m ^ 2 + (z : ℝ) ^ 3 * s.mixedRight (n + 1) * m +
      s.movingConstant (n + 1) z)

theorem continuous_secondCoefficient (i : Fin (n + 2)) (j : Fin (n + 1)) :
    Continuous (fun z ↦ s.secondCoefficient n z i j) := by
  have hi := s.continuous_movingValue (n + 1) 0 i
  have hj := s.continuous_movingValue n 1 j
  have hp := s.continuous_potential (n + 1) 0
  have hc : Continuous (s.movingConstant (n + 1)) := by
    unfold movingConstant
    fun_prop
  simp only [secondCoefficient, modeCoefficient]
  fun_prop

theorem secondCoefficient_zero (i : Fin (n + 2)) (j : Fin (n + 1)) :
    s.secondCoefficient n 0 i j = ((i.val : ℝ) - j.val) * ((i.val : ℝ) - j.val - 1) := by
  simp [secondCoefficient, movingConstant, modeCoefficient, movingValue_zero, potential_zero,
    grid, s.origin_succ]
  ring

theorem second_equation (hz : z ≠ 0) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    s.secondCoefficient n z i j * s.movingSecond n z i j =
      2 * s.potential (n + 1) 0 z * (z : ℝ) ^ 3 *
        (s.movingPartner (n + 1) z * s.movingSecond n z) i j := by
  have he := (s.second_modes n (magnitude_nonneg hz)).rescale z
    (s.rho (n + 1) (magnitude z)) i j
  rw [← s.potential_base (n + 1) z hz, ← s.potential_scale (n + 1) z hz] at he
  rw [s.movingSecond_eq n z hz, s.movingPartner_eq (n + 1) z hz]
  simp only [secondCoefficient, s.movingConstant_eq (n + 1) z hz,
    s.movingValue_eq n 1 z zero_le_one hz, s.movingValue_eq (n + 1) 0 z le_rfl hz, add_zero]
  unfold modeCoefficient secondSlope secondConstant at he
  unfold modeCoefficient
  rw [s.potential_scale (n + 1) z hz] at he ⊢
  linear_combination he

theorem movingSecond_pos (hz : z ≠ 0) : ∀ i j, 0 < s.movingSecond n z i j := by
  refine continue_columns 0 (s.movingPartner (n + 1)) (s.movingSecond n)
    (fun u ↦ 2 * s.potential (n + 1) 0 u * (u : ℝ) ^ 3) (s.secondCoefficient n)
    (s.continuous_movingPartner (n + 1)) (s.continuous_movingSecond n)
    (by unfold potential; fun_prop) (s.continuous_secondCoefficient n) (by simp) ?_
    (s.movingPartner_pos (n + 1)) (s.movingSecond_nonzero n) ?_ (s.second_equation n) z hz
  · intro i j
    rw [s.movingSecond_zero, s.secondCoefficient_zero]
    exact inclusion_initial n i j
  · intro u hu
    exact mul_pos (mul_pos (by norm_num) (s.potential_pos _ _ _ le_rfl))
      (pow_pos (parameter_pos hu) 3)

/-- All entries are positive for the second factor of the determinant pair. -/
theorem second_pos {t : ℝ} (ht : 0 ≤ t) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    0 < s.second n t i j := by
  obtain ⟨u, hu, rfl⟩ := exists_parameter ht
  have he := s.movingSecond_pos n u hu i j
  rwa [s.movingSecond_eq n u hu] at he

end LGT.SU3Vertex.Excess

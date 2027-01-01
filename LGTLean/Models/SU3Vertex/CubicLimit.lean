/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicStep
import LGTLean.Net.Krylov.OrderedBasis
import Mathlib.Topology.UnitInterval

/-!
# Sending the baryon magnitude to infinity

Put `z = 1/(t+1)`, where `t` is the baryon magnitude. Multiply the cubic
by `z²`. Its ordered eigenbasis does not change, and now extends
continuously to the identity at `z = 0`. A further fixed increment `h ≥ 0`
of the baryon magnitude gives the same limiting eigenbasis. The rescaled
eigenvalues at zero are the negatives of the centred coordinates.

This concerns the stronger question in `docs/conjectures/seventh_casimir.md`,
motivated by arXiv:2407.19181v2, lines 883–885.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ)

theorem rescale {ζ ρ c : ℝ} (hζ : 0 ≤ ζ) (hρ : 0 < ρ) (hc : 0 < c) :
    s.values n (c * ζ) (c * ρ) = c • s.values n ζ ρ ∧
    s.basis n (c * ζ) (c * ρ) = s.basis n ζ ρ := by
  have he : s.cubic n (c * ζ) (c * ρ) = c • s.cubic n ζ ρ := by
    ext i j
    simp only [cubic, tri, diagonalAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have ha := mul_nonneg hc.le hζ
  have hb := mul_pos hc hρ
  apply ManyBody.ordered_basis_unique (s.basis_isUnit n ha hb)
    (w := fun i : Fin (n + 1) ↦ (-1 : ℝ) ^ i.val) (fun _ ↦ pow_ne_zero _ (by simp))
    (funext (s.alternating_sum n (c * ζ) (c * ρ))) (funext (s.alternating_sum n ζ ρ))
    (s.values_strictAnti n ha hb) _ (s.cubic_basis n ha hb)
  · rw [he, Matrix.smul_mul, s.cubic_basis n hζ hρ, diagonal_smul, Matrix.mul_smul]
  · exact fun _ _ h ↦ mul_lt_mul_of_pos_left (s.values_strictAnti n hζ hρ h) hc

/-- Baryon magnitude on the punctured interval. -/
def magnitude (z : unitInterval) : ℝ := (z : ℝ)⁻¹ - 1

theorem parameter_pos {z : unitInterval} (hz : z ≠ 0) : 0 < (z : ℝ) :=
  unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hz)

theorem magnitude_nonneg {z : unitInterval} (hz : z ≠ 0) : 0 ≤ magnitude z :=
  sub_nonneg.mpr ((one_le_inv₀ (parameter_pos hz)).mpr z.property.2)

theorem exists_parameter {t : ℝ} (ht : 0 ≤ t) :
    ∃ z : unitInterval, z ≠ 0 ∧ magnitude z = t := by
  have h : 0 < t + 1 := by linarith
  let z : unitInterval := ⟨(t + 1)⁻¹, (inv_pos.mpr h).le, inv_le_one_of_one_le₀ (by linarith)⟩
  exact ⟨z, unitInterval.coe_ne_zero.mp (ne_of_gt (inv_pos.mpr h)), by simp [z, magnitude]⟩

variable (h : ℝ) (z : unitInterval)

/-- The rescaled linear coefficient at baryon magnitude `t + h`. -/
def potential : ℝ := (1 + h * z) * (1 + (s.w n + 1 + h) * z)

theorem potential_pos (hh : 0 ≤ h) : 0 < s.potential n h z := by
  have hw : 0 ≤ s.w n := le_trans (by positivity) (s.w_bound n)
  have hz := z.property.1
  unfold potential
  positivity

theorem continuous_potential : Continuous (s.potential n h) := by
  unfold potential
  fun_prop

theorem potential_zero : s.potential n h 0 = 1 := by simp [potential]

theorem potential_eq (hz : z ≠ 0) :
    s.potential n h z = (z : ℝ) ^ 2 * s.rho n (magnitude z + h) := by
  have hn := unitInterval.coe_ne_zero.mpr hz
  unfold potential rho magnitude
  field_simp
  ring

/-- The basis at the rescaled parameters. -/
def movingBasis : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  s.basis n ((z : ℝ) ^ 2) (s.potential n h z)

/-- The rescaled centred eigenvalue on each branch. -/
def movingValue (i : Fin (n + 1)) : ℝ :=
  s.values n ((z : ℝ) ^ 2) (s.potential n h z) i -
    ((z : ℝ) ^ 2 * (s.constB n - s.constA n) + s.potential n h z * s.origin n)

theorem movingBasis_zero : s.movingBasis n h 0 = 1 := by
  simp [movingBasis, potential_zero, s.basis_zero n one_pos]

theorem movingValue_zero (i : Fin (n + 1)) :
    s.movingValue n h 0 i = -grid n (s.origin n) i := by
  simp [movingValue, potential_zero, s.values_zero n one_pos, grid]
  ring

theorem continuous_movingBasis (hh : 0 ≤ h) : Continuous (s.movingBasis n h) :=
  s.continuous_basis n (continuous_subtypeVal.pow 2) (s.continuous_potential n h)
    (fun _ ↦ sq_nonneg _) (fun z ↦ s.potential_pos n h z hh)

theorem continuous_movingBasis_inv (hh : 0 ≤ h) :
    Continuous (fun z ↦ (s.movingBasis n h z)⁻¹) :=
  s.continuous_basis_inv n (continuous_subtypeVal.pow 2) (s.continuous_potential n h)
    (fun _ ↦ sq_nonneg _) (fun z ↦ s.potential_pos n h z hh)

theorem continuous_movingValue (i : Fin (n + 1)) :
    Continuous (fun z ↦ s.movingValue n h z i) :=
  (s.continuous_values n (continuous_subtypeVal.pow 2) (s.continuous_potential n h) i).sub
    (((continuous_subtypeVal.pow 2).mul continuous_const).add
      ((s.continuous_potential n h).mul continuous_const))

theorem movingBasis_eq (hh : 0 ≤ h) (hz : z ≠ 0) :
    s.movingBasis n h z = s.basis n 1 (s.rho n (magnitude z + h)) := by
  have hr := s.rho_pos n (add_nonneg (magnitude_nonneg hz) hh)
  have he := (s.rescale n zero_le_one hr (pow_pos (parameter_pos hz) 2)).2
  rwa [mul_one, ← s.potential_eq n h z hz] at he

theorem movingValue_eq (hh : 0 ≤ h) (hz : z ≠ 0) (i : Fin (n + 1)) :
    s.movingValue n h z i = (z : ℝ) ^ 2 * s.spectrum n (magnitude z + h) i := by
  have hr := s.rho_pos n (add_nonneg (magnitude_nonneg hz) hh)
  have he := (s.rescale n zero_le_one hr (pow_pos (parameter_pos hz) 2)).1
  rw [mul_one] at he
  rw [movingValue, s.potential_eq n h z hz, he, Pi.smul_apply, smul_eq_mul, spectrum, scalar]
  ring

end LGT.SU3Vertex.Excess

/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicLimit

/-!
# The tridiagonal limit of the companion

Write `H = H₀ - ρK`. Although `J` grows as the square of the baryon
magnitude, the off-diagonal entries of `J` in the ordered cubic basis
grow at most linearly. Indeed, `z³(ρJ - H²)` has a continuous extension
to `z = 0` with value `[K,H₀]`. Its two nearest-neighbour diagonals are
strictly positive. This supplies the starting signs for the continuation
in `docs/conjectures/seventh_casimir.md` (motivation, arXiv:2407.19181v2,
lines 883–885).
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

/-- The rescaled difference of the two ratios on an edge. -/
def movingRatio : ℝ := 2 + (s.w n + 1) * z

theorem movingRatio_eq (hz : z ≠ 0) :
    s.movingRatio n z = (z : ℝ) * s.ratioGap n (magnitude z) := by
  have hn := unitInterval.coe_ne_zero.mpr hz
  unfold movingRatio ratioGap magnitude
  field_simp
  ring

theorem potential_base (hz : z ≠ 0) :
    s.potential n 0 z = (z : ℝ) ^ 2 * s.rho n (magnitude z) := by
  simpa only [add_zero] using s.potential_eq n 0 z hz

theorem remove_potential (t : ℝ) :
    s.H n t = s.H n (-1) - s.rho n t • s.K n := by
  ext i j
  simp only [H, K, cubic, tri, diagonalAt, scalar, rho, Matrix.of_apply, grid,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, diagonal_apply]
  split_ifs <;> ring

/-- Subtract the square before multiplying by the third power of `z`. -/
def movingOperator : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  s.potential n 0 z •
    (((3 * (z : ℝ) + s.movingRatio n z) / 2) • (s.K n * s.H n (-1)) +
     ((3 * (z : ℝ) - s.movingRatio n z) / 2) • (s.H n (-1) * s.K n) +
     ((z : ℝ) * s.w n * (s.w n + 2) / 2) • (s.K n * s.K n) +
     ((z : ℝ) * s.bias n) • s.K n) -
  (z : ℝ) ^ 3 • (s.H n (-1) * s.H n (-1))

/-- The eigenbasis is taken at the same value of the parameter as `H`. -/
def movingPartner : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  coordinates (s.movingBasis n 0 z) (s.movingBasis n 0 z) (s.movingOperator n z)

theorem continuous_movingOperator : Continuous (s.movingOperator n) := by
  unfold movingOperator potential movingRatio
  fun_prop

theorem continuous_movingPartner : Continuous (s.movingPartner n) :=
  (s.continuous_movingBasis_inv n 0 le_rfl).matrix_mul
    ((s.continuous_movingOperator n).matrix_mul (s.continuous_movingBasis n 0 le_rfl))

theorem movingOperator_eq (hz : z ≠ 0) :
    s.movingOperator n z = (z : ℝ) ^ 3 •
      (s.rho n (magnitude z) • s.J n (magnitude z) -
        s.H n (magnitude z) * s.H n (magnitude z)) := by
  rw [movingOperator, s.potential_base n z hz, s.movingRatio_eq n z hz, J,
    s.remove_potential n (magnitude z)]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, rho, ratioGap]
  module

theorem movingPartner_eq (hz : z ≠ 0) :
    s.movingPartner n z = (z : ℝ) ^ 3 •
      (s.rho n (magnitude z) • s.partner n (magnitude z) -
        diagonal (fun i ↦ s.spectrum n (magnitude z) i ^ 2)) := by
  have hv := s.basis_isUnit n zero_le_one (s.rho_pos n (magnitude_nonneg hz))
  rw [movingPartner, s.movingBasis_eq n 0 z le_rfl hz, add_zero, s.movingOperator_eq n z hz,
    map_smul, map_sub, map_smul, coordinates_mul _ hv _,
    coordinates_eigen hv (s.H_basis n (magnitude_nonneg hz)), diagonal_mul_diagonal]
  simp only [partner, sq]

theorem movingPartner_offDiag (hz : z ≠ 0) {i j : Fin (n + 1)} (hij : i ≠ j) :
    s.movingPartner n z i j =
      ((z : ℝ) ^ 3 * s.rho n (magnitude z)) * s.partner n (magnitude z) i j := by
  rw [s.movingPartner_eq n z hz]
  simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_ne _ hij, smul_eq_mul,
    sub_zero, mul_assoc]

theorem movingPartner_zero :
    s.movingPartner n 0 = s.K n * s.H n (-1) - s.H n (-1) * s.K n := by
  rw [movingPartner, s.movingBasis_zero, coordinates_apply]
  norm_num [movingOperator, potential_zero, movingRatio, sub_eq_add_neg]

/-- At the endpoint the only nonzero entries are between neighbours. -/
theorem movingPartner_initial (i j : Fin (n + 1)) (hij : i ≠ j) :
    0 ≤ s.movingPartner n 0 i j ∧ (s.movingPartner n 0 i j = 0 →
      1 < ((i.val : ℝ) - j.val) ^ 2) := by
  rw [s.movingPartner_zero, K, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
    smul_eq_mul, mul_zero, sub_zero, cubic, tri, Matrix.of_apply, ite_eq_right hij, grid]
  by_cases h : i.val = j.val + 1
  · have h' : j.val ≠ i.val + 1 := by omega
    have hp := s.B_pos n (x := j.val) (by exact_mod_cast (show j.val < n by omega))
    rw [ite_eq_left h, ite_eq_right h', h, Nat.cast_add_one]
    constructor <;> [skip; intro he] <;> nlinarith
  by_cases h' : j.val = i.val + 1
  · have hp := s.A_pos (x := (i.val : ℝ) + 1) (by positivity)
    rw [ite_eq_right h, ite_eq_left h', h', Nat.cast_add_one]
    constructor <;> [skip; intro he] <;> nlinarith
  rw [ite_eq_right h, ite_eq_right h']
  have hi : i.val ≠ j.val := fun e ↦ hij (Fin.ext e)
  constructor
  · simp
  intro _
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hd : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast (show i.val + 2 ≤ j.val by omega)
    nlinarith [sq_nonneg ((i.val : ℝ) - j.val + 2)]
  · have hd : (j.val : ℝ) + 2 ≤ i.val := by exact_mod_cast (show j.val + 2 ≤ i.val by omega)
    nlinarith [sq_nonneg ((j.val : ℝ) - i.val + 2)]

end LGT.SU3Vertex.Excess

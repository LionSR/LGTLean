/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicPartner
import LGTLean.Models.SU3Vertex.CubicCreation

/-!
# Changing the length of the cubic chain

In centred coordinates the two creators take the ket at `y` to the sum of
the kets at `y-1/2` and `y+1/2`. A mixed commutator with the two cubics,
for baryon numbers differing by one, has the same two bands.
Its coefficients are affine functions of the column coordinate.

This concerns the stronger question in `docs/conjectures/seventh_casimir.md`,
motivated by arXiv:2407.19181v2, lines 883–885.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (t : ℝ)

/-- The factor other than `t+1` in the linear potential. -/
def scale : ℝ := s.w n + t + 2

theorem scale_pos (ht : 0 ≤ t) : 0 < s.scale n t := by
  unfold scale
  linarith [s.w_bound n, Nat.cast_nonneg (α := ℝ) n]

theorem rho_eq : s.rho n t = s.scale n t * (t + 1) := mul_comm _ _

theorem gap_eq : s.ratioGap n t = s.scale n t + (t + 1) := by
  unfold scale ratioGap
  ring

theorem H_succ : s.H n (t + 1) = s.H n t - (s.ratioGap n t + 1) • s.K n := by
  ext i j
  simp only [H, K, cubic, tri, diagonalAt, scalar, s.rho_succ, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, diagonal_apply, grid]
  split_ifs <;> ring

/-- Two consecutive cubics on the same interval determine the companion. -/
theorem same_interval :
    (2 * (s.ratioGap n t + 1)) • s.J n t =
      (s.ratioGap n t - 1) • (s.H n (t + 1) * s.H n (t + 1)) -
      (2 * s.ratioGap n t) • (s.H n (t + 1) * s.H n t) +
      (s.ratioGap n t + 1) • (s.H n t * s.H n t) +
      (2 * s.bias n) • (s.H n t - s.H n (t + 1)) := by
  rw [s.H_succ, J]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul]
  module

private theorem linA_succ :
    s.linA n = s.linA (n + 1) - s.w (n + 1) / 2 + 3 / 4 := by
  unfold linA
  rw [s.origin_succ, s.w_succ]
  unfold w origin
  ring

private theorem linB_succ :
    s.linB n = s.linB (n + 1) + s.w (n + 1) / 2 - 3 / 4 := by
  unfold linB
  rw [s.origin_succ, s.w_succ]
  push_cast
  unfold w origin
  ring

theorem left_step (x : ℝ) : s.left n x = s.left (n + 1) (x - 1 / 2) := by
  rw [left, left, s.origin_succ, sub_sub_sub_cancel_right]

theorem right_step (x : ℝ) : s.right n x = s.right (n + 1) (x + 1 / 2) := by
  rw [right, right, s.origin_succ]
  unfold B
  push_cast
  ring

theorem diag_step (x : ℝ) :
    (s.edge n (t + 1)).d x = (s.edge (n + 1) t).d x + (t + 1 / 2) * x := by
  simp only [Sextic.d, edge, rho]
  rw [s.linA_succ n, s.linB_succ n, s.w_succ n]
  ring

theorem inclusion_acts :
    Acts (grid (n + 1) (s.origin (n + 1))) (grid n (s.origin n)) (pairInclusion n)
      (fun z x ↦ z (x - 1 / 2) + z (x + 1 / 2)) := by
  intro z j
  simp [grid, pairInclusion, Finset.sum_add_distrib, add_mul, s.origin_succ]
  congr 2 <;> ring

/-- The sum of the two linear coefficients in the centred cubics. -/
def q : ℝ := s.linA n + s.linB n

def step (z : Test) (y : ℝ) : ℝ :=
  (-s.scale n t * y + (s.rho n t - s.q n) / 2) * z (y - 1 / 2) +
    (-s.scale n t * y - (s.rho n t + s.q n) / 2) * z (y + 1 / 2)

theorem step_acts :
    Acts (grid (n + 1) (s.origin (n + 1))) (grid n (s.origin n))
      (s.H (n + 1) t * pairInclusion n - pairInclusion n * s.H n (t + 1))
      (s.step (n + 1) t) := by
  refine (((s.H_acts (n + 1) t).mul (s.inclusion_acts n)).sub
    ((s.inclusion_acts n).mul (s.H_acts n (t + 1)))).congr ?_
  intro z x
  simp only [Sextic.act, s.left_step n, s.right_step n, s.diag_step n, step,
    show x - 1 - 1 / 2 = x - 1 / 2 - 1 by ring, show x - 1 + 1 / 2 = x - 1 / 2 by ring,
    show x + 1 - 1 / 2 = x + 1 / 2 by ring, show x + 1 + 1 / 2 = x + 1 / 2 + 1 by ring,
    show x - 1 / 2 + 1 = x + 1 / 2 by ring, show x + 1 / 2 - 1 = x - 1 / 2 by ring]
  simp only [left, right, s.A_at, s.B_at, Sextic.d, edge, rho, scale, q]
  ring

end LGT.SU3Vertex.Excess

/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicPartner
import LGTLean.Models.SU3Vertex.CubicCreation

/-!
# The cubic matrices of two consecutive chains

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of order
`n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`. For `ζ = 1` and `ρ = s.rho n t = (t + 1) (w + t + 2)`,
`w = 3 n + a + b + c + d`, the matrix `4 C` plus a constant is that of the cubic operator
(`cubicOperator`) in the `n + 1` naive kets of a sector of a trivalent `SU(3)` vertex with `t`
unpaired determinants.

Let `y_j = p + j`, `p = (a + b - 3 n - c - d) / 6`, be the centred coordinates of the sites,
`K = s.K n` the diagonal matrix of the `y_j`, and `H(t) = s.H n t` the matrix `C` for these `ζ, ρ`
minus the constant term `s.scalar n t` of its diagonal as a polynomial in `y_j`. With
`u = w + 2 t + 3` (`s.ratioGap n t`) and `β = s.bias n` let
`J(t) = (1 + u)/2 • K H + (1 - u)/2 • H K + (u² - 1)/2 • K² + β • K` (`s.J n t`), called the
companion of `H`.

This file compares these matrices for neighbouring values of `t` and `n`. With `L = w + t + 2`
(`s.scale n t`) one has `ρ = L (t + 1)` and `u = L + t + 1`.

* For fixed length, `H(t + 1) = H(t) - (u + 1) K`. So, for `u ≠ -1`, the matrix `K`, and hence the
  companion `J(t)`, is a polynomial in `H(t)` and `H(t + 1)` (`Excess.same_interval`).
* The product of the two determinant creators maps ket `j` to the sum of the kets `j` and `j + 1`
  of the longer chain. In centred coordinates the ket at `y` goes to the sum of those at `y - 1/2`
  and `y + 1/2`. Let `E = pairInclusion n` be its matrix. The matrix
  `S = H_{n+1}(t) E - E H_n(t + 1)` has only the two diagonals of `E`, and its entries are affine
  functions of `y` (`Excess.step_acts`).

These formulas lead to quadratic identities for the change of eigenbasis (`CubicTransfer.lean`),
for the stronger question in `docs/conjectures/seventh_casimir.md`, motivated by
arXiv:2407.19181v2, lines 883–885.

Matrices are computed by their action on functions of a real variable, restricted to the sites
(`ManyBody.ThreeTerm.Acts`).

## Main definitions

* `LGT.SU3Vertex.Excess.scale` — the number `L = w + t + 2`.
* `LGT.SU3Vertex.Excess.step` — the two-term operator given by the matrix `S`.

## Main results

* `LGT.SU3Vertex.Excess.H_succ`, `LGT.SU3Vertex.Excess.same_interval` — the change of `t` at fixed
  length.
* `LGT.SU3Vertex.Excess.step_acts` — the matrix `S`.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (t : ℝ)

/-- The factor `L = w + t + 2` of `ρ = L (t + 1)`. -/
def scale : ℝ := s.w n + t + 2

/-- The number `L = w + t + 2` is positive for `t ≥ 0`. -/
theorem scale_pos (ht : 0 ≤ t) : 0 < s.scale n t := by
  unfold scale
  linarith [s.w_bound n, Nat.cast_nonneg (α := ℝ) n]

/-- The linear coefficient is `ρ = L (t + 1)`. -/
theorem rho_eq : s.rho n t = s.scale n t * (t + 1) := mul_comm _ _

/-- The number `u = w + 2 t + 3` is `L + (t + 1)`. -/
theorem gap_eq : s.ratioGap n t = s.scale n t + (t + 1) := by
  unfold scale ratioGap
  ring

/-- Increasing `t` by one at fixed length: `H(t + 1) = H(t) - (u + 1) K`, with
`u = s.ratioGap n t`. -/
theorem H_succ : s.H n (t + 1) = s.H n t - (s.ratioGap n t + 1) • s.K n := by
  ext i j
  simp only [H, K, cubic, tri, diagonalAt, scalar, s.rho_succ, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, diagonal_apply, grid]
  split_ifs <;> ring

/-- The companion as a polynomial in the cubic matrices for `t` and `t + 1` at the same length:
with `H = H(t)`, `R = H(t + 1)`,
`2 (u + 1) J(t) = (u - 1) R² - 2 u R H + (u + 1) H² + 2 β (H - R)`. -/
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

/-- The entries above the diagonal for the lengths `n` and `n + 1`, in the centred coordinates of
each. -/
theorem left_step (x : ℝ) : s.left n x = s.left (n + 1) (x - 1 / 2) := by
  rw [left, left, s.origin_succ, sub_sub_sub_cancel_right]

/-- The entries below the diagonal for the lengths `n` and `n + 1`, in the centred coordinates of
each. -/
theorem right_step (x : ℝ) : s.right n x = s.right (n + 1) (x + 1 / 2) := by
  rw [right, right, s.origin_succ]
  unfold B
  push_cast
  ring

/-- The centred diagonal for length `n` and `t + 1` is that for length `n + 1` and `t` plus
`(t + 1/2) x`. -/
theorem diag_step (x : ℝ) :
    (s.edge n (t + 1)).d x = (s.edge (n + 1) t).d x + (t + 1 / 2) * x := by
  simp only [Sextic.d, edge, rho]
  rw [s.linA_succ n, s.linB_succ n, s.w_succ n]
  ring

/-- In centred coordinates the transpose of `E` maps a function `z` to `z(x - 1/2) + z(x + 1/2)`. -/
theorem inclusion_acts :
    Acts (grid (n + 1) (s.origin (n + 1))) (grid n (s.origin n)) (pairInclusion n)
      (fun z x ↦ z (x - 1 / 2) + z (x + 1 / 2)) := by
  intro z j
  simp [grid, pairInclusion, Finset.sum_add_distrib, add_mul, s.origin_succ]
  congr 2 <;> ring

/-- The sum `α₁ + β₁` of the linear coefficients of `A` and `B` in the centred coordinate. -/
def q : ℝ := s.linA n + s.linB n

/-- The operator `z ↦ (-L y + (ρ - q)/2) z(y - 1/2) + (-L y - (ρ + q)/2) z(y + 1/2)` on functions
of a real variable, with `L = s.scale n t`, `ρ = s.rho n t`, `q = s.q n`. -/
def step (z : Test) (y : ℝ) : ℝ :=
  (-s.scale n t * y + (s.rho n t - s.q n) / 2) * z (y - 1 / 2) +
    (-s.scale n t * y - (s.rho n t + s.q n) / 2) * z (y + 1 / 2)

/-- The matrix `S = H_{n+1}(t) E - E H_n(t + 1)` acts on functions of the centred coordinate by
the two-term operator `s.step (n + 1) t`. -/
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

/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicExcess
import LGTLean.Net.CommutingPencil.Sextic

/-!
# Centred coordinates for the cubic matrix of an `SU(3)` vertex

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of order
`n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`. For `ζ = 1` and `ρ = s.rho n t = (t + 1) (w + t + 2)`,
`w = 3 n + a + b + c + d`, the matrix `4 C` plus a constant is that of the cubic operator
(`cubicOperator`) in the `n + 1` naive kets of a sector of a trivalent `SU(3)` vertex with `t`
unpaired determinants.

In the coordinate `y = p + j` with `p = (a + b - 3 n - c - d) / 6` the quadratic coefficients of
the two products agree:

  `A(y - p) = y³ + (w / 2) y² + α₁ y + α₀`,   `B(y - p) = -y³ + (w / 2) y² + β₁ y + β₀`

with explicit `α₁ = s.linA n`, `β₁ = s.linB n`, `α₀ = s.constA n`, `β₀ = s.constB n`. So the
diagonal of `C` becomes an odd cubic polynomial plus a constant, and the product of the two
opposite entries on the edge between `y - 1/2` and `y + 1/2` is a polynomial of degree six,

  `-A(y + 1/2 - p) B(y - 1/2 - p) = W(y)`.

The data of both polynomials are collected in `s.edge n t : ManyBody.CommutingPencil.Sextic`. The
relation between them is the one needed in `ManyBody.CommutingPencil.Sextic.isCubicPair` for a
double commutator identity (`CubicPartner.lean`). This is the form of arXiv:2110.03521v1,
equations (64a)–(64b), with translated coordinates.

## Main definitions

* `LGT.SU3Vertex.Excess.origin` — the number `p`.
* `LGT.SU3Vertex.Excess.ratioGap`, `LGT.SU3Vertex.Excess.bias`, `LGT.SU3Vertex.Excess.scalar` —
  the numbers `u = w + 2 t + 3`, `β₀ - α₀ + (w + 2) (α₁ + β₁) / 2` and the constant term of the
  diagonal.
* `LGT.SU3Vertex.Excess.edge` — the polynomials of degree six and three.

## Main results

* `LGT.SU3Vertex.Excess.A_at`, `LGT.SU3Vertex.Excess.B_at` — `A` and `B` in the centred
  coordinate.
* `LGT.SU3Vertex.Excess.edge_product`, `LGT.SU3Vertex.Excess.edge_diagonal` — off-diagonal
  products and diagonal entries.
* `LGT.SU3Vertex.Excess.origin_succ`, `LGT.SU3Vertex.Excess.rho_succ` — the change with `n` and
  `t`.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ)

/-- The centred coordinate `p = (a + b - 3 n - c - d) / 6` of site `0`. Site `j` has the
coordinate `p + j`. -/
def origin : ℝ := (s.a + s.b - (3 * n + s.c + s.d)) / 6

/-- The coefficient `α₁` of `y` in `A(y - p)`. -/
def linA : ℝ := 3 * s.origin n ^ 2 - 2 * (s.a + s.b) * s.origin n + s.a * s.b

/-- The coefficient `β₁` of `y` in `B(y - p)`. -/
def linB : ℝ :=
  -(3 * (n + s.origin n) ^ 2 + 2 * (s.c + s.d) * (n + s.origin n) + s.c * s.d)

/-- The constant term `α₀ = A(-p)` of `A(y - p)`. -/
def constA : ℝ := s.A (-s.origin n)

/-- The constant term `β₀ = B(-p)` of `B(y - p)`. -/
def constB : ℝ := s.B n (-s.origin n)

/-- The increasing product in the centred coordinate, `A(y - p) = y³ + (w / 2) y² + α₁ y + α₀`. -/
theorem A_at (x : ℝ) :
    s.A (x - s.origin n) =
      x ^ 3 + s.w n / 2 * x ^ 2 + s.linA n * x + s.constA n := by
  unfold constA A linA
  have he : s.a + s.b - 3 * s.origin n = s.w n / 2 := by unfold origin w; ring
  linear_combination x ^ 2 * he

/-- The decreasing product in the centred coordinate, `B(y - p) = -y³ + (w / 2) y² + β₁ y + β₀`. -/
theorem B_at (x : ℝ) :
    s.B n (x - s.origin n) =
      -x ^ 3 + s.w n / 2 * x ^ 2 + s.linB n * x + s.constB n := by
  unfold constB B linB
  have he : s.c + s.d + 3 * (n + s.origin n) = s.w n / 2 := by unfold origin w; ring
  linear_combination x ^ 2 * he

/-- The number `u = w + 2 t + 3`. It is the difference of the two ratios of the entries of the
companion `J` (`CubicPartner.lean`) to those of the cubic matrix on the same edge. -/
def ratioGap (t : ℝ) : ℝ := s.w n + 2 * t + 3

/-- The number `β₀ - α₀ + (w + 2) (α₁ + β₁) / 2`, the coefficient of `y³` in `-W` and of `K` in
the companion `J`. -/
def bias : ℝ := s.constB n - s.constA n + (s.w n + 2) * (s.linA n + s.linB n) / 2

/-- The constant term `β₀ - α₀ + ρ p` of the diagonal of the cubic matrix in the centred
coordinate. -/
def scalar (t : ℝ) : ℝ := s.constB n - s.constA n + s.rho n t * s.origin n

/-- The coefficients of the polynomial `W(y) = -A(y + 1/2 - p) B(y - 1/2 - p)` of degree six and
of the cubic polynomial giving the centred diagonal, in the form used for the double commutator. -/
def edge (t : ℝ) : Sextic :=
  let u := s.w n / 2 + 3 / 2
  let c := s.linA n + s.w n / 2 + 3 / 4
  let e := -s.linB n + s.w n / 2 + 3 / 4
  let a := s.constA n + s.linA n / 2 + (s.w n + 1) / 8
  let b := s.constB n - s.linB n / 2 + (s.w n + 1) / 8
  ⟨s.linA n - s.linB n + s.rho n t, s.ratioGap n t, s.bias n,
    c * e - u * (a + b), a * e - b * c, -a * b⟩

/-- The product of the two opposite entries of the cubic matrix on the edge from `x` to `x + 1` is
`W(x + 1/2)`. -/
theorem edge_product (t x : ℝ) :
    s.B n (x - s.origin n) * -s.A (x + 1 - s.origin n) = (s.edge n t).W (x + 1 / 2) := by
  rw [s.A_at, s.B_at]
  simp only [Sextic.W, edge, rho, ratioGap, bias]
  ring

/-- In the centred coordinate `x` the diagonal entry of the cubic matrix minus `s.scalar n t` is
the odd polynomial `-2 x³ - (α₁ - β₁ + ρ) x`. -/
theorem edge_diagonal (t x : ℝ) :
    s.diagonalAt n 1 (s.rho n t) (x - s.origin n) - s.scalar n t = (s.edge n t).d x := by
  rw [diagonalAt, s.A_at, s.B_at]
  simp only [scalar, Sextic.d, edge]
  ring

/-- Increasing the length by one moves the centred coordinate of the first site by `-1/2`. It does
not depend on `t`. -/
theorem origin_succ : s.origin (n + 1) = s.origin n - 1 / 2 := by
  unfold origin
  push_cast
  ring

/-- Increasing the length by one increases the sum of the six powers by three. -/
theorem w_succ : s.w (n + 1) = s.w n + 3 := by
  unfold w
  push_cast
  ring

/-- Increasing `t` by one increases the coefficient `ρ` by `u + 1`, where `u = s.ratioGap n t`. -/
theorem rho_succ (t : ℝ) : s.rho n (t + 1) = s.rho n t + (s.ratioGap n t + 1) := by
  unfold rho ratioGap
  ring

end LGT.SU3Vertex.Excess

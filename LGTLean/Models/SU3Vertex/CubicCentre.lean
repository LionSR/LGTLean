/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicExcess
import LGTLean.Net.CommutingPencil.Sextic

/-!
# Centring the cubic of a trivalent vertex

Translate the column coordinate so that the two products of powers have
the same quadratic coefficient. Their difference then has no quadratic
term. The product of opposite entries at the midpoint of each edge is
the sextic occurring in the double commutator. This is the form of
arXiv:2110.03521v1, equations (64a)–(64b), with translated coordinates.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ)

/-- At the site of index `j`, the new coordinate is `origin + j`. -/
def origin : ℝ := (s.a + s.b - (3 * n + s.c + s.d)) / 6

/-- The linear coefficient of the increasing product in the new coordinate. -/
def linA : ℝ := 3 * s.origin n ^ 2 - 2 * (s.a + s.b) * s.origin n + s.a * s.b

/-- The linear coefficient of the decreasing product in the new coordinate. -/
def linB : ℝ :=
  -(3 * (n + s.origin n) ^ 2 + 2 * (s.c + s.d) * (n + s.origin n) + s.c * s.d)

def constA : ℝ := s.A (-s.origin n)

def constB : ℝ := s.B n (-s.origin n)

theorem A_at (x : ℝ) :
    s.A (x - s.origin n) =
      x ^ 3 + s.w n / 2 * x ^ 2 + s.linA n * x + s.constA n := by
  unfold constA A linA
  have he : s.a + s.b - 3 * s.origin n = s.w n / 2 := by unfold origin w; ring
  linear_combination x ^ 2 * he

theorem B_at (x : ℝ) :
    s.B n (x - s.origin n) =
      -x ^ 3 + s.w n / 2 * x ^ 2 + s.linB n * x + s.constB n := by
  unfold constB B linB
  have he : s.c + s.d + 3 * (n + s.origin n) = s.w n / 2 := by unfold origin w; ring
  linear_combination x ^ 2 * he

/-- The difference of the two ratios on the same edge. -/
def ratioGap (t : ℝ) : ℝ := s.w n + 2 * t + 3

def bias : ℝ := s.constB n - s.constA n + (s.w n + 2) * (s.linA n + s.linB n) / 2

/-- The scalar removed from the cubic when translating the coordinate. -/
def scalar (t : ℝ) : ℝ := s.constB n - s.constA n + s.rho n t * s.origin n

/-- Product `-A(y + 1/2) B(y - 1/2)` in the translated coordinate `y`. -/
def edge (t : ℝ) : Sextic :=
  let u := s.w n / 2 + 3 / 2
  let c := s.linA n + s.w n / 2 + 3 / 4
  let e := -s.linB n + s.w n / 2 + 3 / 4
  let a := s.constA n + s.linA n / 2 + (s.w n + 1) / 8
  let b := s.constB n - s.linB n / 2 + (s.w n + 1) / 8
  ⟨s.linA n - s.linB n + s.rho n t, s.ratioGap n t, s.bias n,
    c * e - u * (a + b), a * e - b * c, -a * b⟩

theorem edge_product (t x : ℝ) :
    s.B n (x - s.origin n) * -s.A (x + 1 - s.origin n) = (s.edge n t).W (x + 1 / 2) := by
  rw [s.A_at, s.B_at]
  simp only [Sextic.W, edge, rho, ratioGap, bias]
  ring

theorem edge_diagonal (t x : ℝ) :
    s.diagonalAt n 1 (s.rho n t) (x - s.origin n) - s.scalar n t = (s.edge n t).d x := by
  rw [diagonalAt, s.A_at, s.B_at]
  simp only [scalar, Sextic.d, edge]
  ring

/-- Incrementing the baryon number leaves the centred coordinate unchanged.
Incrementing the length moves it by half a step. -/
theorem origin_succ : s.origin (n + 1) = s.origin n - 1 / 2 := by
  unfold origin
  push_cast
  ring

theorem w_succ : s.w (n + 1) = s.w n + 3 := by
  unfold w
  push_cast
  ring

theorem rho_succ (t : ℝ) : s.rho n (t + 1) = s.rho n t + (s.ratioGap n t + 1) := by
  unfold rho ratioGap
  ring

end LGT.SU3Vertex.Excess

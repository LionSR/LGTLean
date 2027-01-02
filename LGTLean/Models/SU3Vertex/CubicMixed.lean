/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicStep

/-!
# A quadratic identity between the cubic matrices of adjacent chains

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

Let `E = pairInclusion n` be the `(n + 2) × (n + 1)` matrix with ones at `i = j` and `i = j + 1`,
which is the matrix of the product of the two determinant creators in the naive kets. Write
`H = H_{n+1}(t)` for the cubic matrix of the longer chain, `R = H_n(t + 1)` for that of the
shorter one with `t` raised by one, and `S = H E - E R`. The matrix `S` has only the two diagonals
of `E`. With `L = w' + t + 2`, where `w'` belongs to the longer chain, the result is

  `2 L J_{n+1}(t) E = L H S - (L + 2) S R + c₁ H E + c₂ E R + c₃ E`

with scalars `c₁ = s.mixedLeft (n + 1)`, `c₂ = s.mixedRight (n + 1)`,
`c₃ = s.mixedConst (n + 1) t`. In the eigenbases of `H` and `R` it becomes a quadratic equation
for the columns of the transition matrix (`Excess.second_modes` in `CubicTransfer.lean`).

The proof compares the coefficients of a test function at the four points `x ± 1/2`, `x ± 3/2`
reached by both sides.

Motivation: the stronger question in `docs/conjectures/seventh_casimir.md`, arXiv:2407.19181v2,
lines 883–885.

## Main results

* `LGT.SU3Vertex.Excess.next_interval` — the identity, for all real `t`.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (t : ℝ)

/-- The coefficient `c₁` of `H E`. The parameters are those of the longer chain. -/
def mixedLeft : ℝ := s.q n - 2 * (s.constB n - s.constA n)

/-- The coefficient `c₂` of `E R`. The parameters are those of the longer chain. -/
def mixedRight : ℝ := 2 * (s.constB n - s.constA n - s.q n)

/-- The coefficient `c₃` of `E`. The parameters are those of the longer chain. -/
def mixedConst : ℝ :=
  -(s.scale n t ^ 3) * ((t + 1) ^ 2 - 1) / 4 -
    s.scale n t ^ 2 * t * (s.linA n - s.linB n) / 2 +
    s.scale n t * t * (s.constA n + s.constB n) + (2 - s.scale n t) * (s.q n) ^ 2 / 4 -
    s.q n * (s.constB n - s.constA n)

set_option maxHeartbeats 2400000 in
-- Compare the coefficients of the test function at the four half-integers.
/-- With `H = H_{n+1}(t)`, `R = H_n(t + 1)`, `S = H E - E R` and `L = s.scale (n + 1) t`, one has
`2 L J_{n+1}(t) E = L H S - (L + 2) S R + c₁ H E + c₂ E R + c₃ E`, for every real `t`. -/
theorem next_interval :
    (2 * s.scale (n + 1) t) • (s.J (n + 1) t * pairInclusion n) =
      s.scale (n + 1) t • (s.H (n + 1) t *
        (s.H (n + 1) t * pairInclusion n - pairInclusion n * s.H n (t + 1))) -
      (s.scale (n + 1) t + 2) •
        ((s.H (n + 1) t * pairInclusion n - pairInclusion n * s.H n (t + 1)) * s.H n (t + 1)) +
      s.mixedLeft (n + 1) • (s.H (n + 1) t * pairInclusion n) +
      s.mixedRight (n + 1) • (pairInclusion n * s.H n (t + 1)) +
      s.mixedConst (n + 1) t • pairInclusion n := by
  have g := s.inclusion_acts n
  have e := s.step_acts n t
  have h := s.H_acts (n + 1) t
  have r := s.H_acts n (t + 1)
  have he := ((s.J_acts (n + 1) t).mul g).smul (2 * s.scale (n + 1) t)
  have hr := (((((h.mul e).smul (s.scale (n + 1) t)).sub
    ((e.mul r).smul (s.scale (n + 1) t + 2))).add
    ((h.mul g).smul (s.mixedLeft (n + 1)))).add
    ((g.mul r).smul (s.mixedRight (n + 1)))).add (g.smul (s.mixedConst (n + 1) t))
  refine he.ext hr (grid_injective _ _) ?_
  intro z x
  simp only [Sextic.act, Sextic.companion, s.left_step n, s.right_step n, s.diag_step n, step,
    show x - 1 - 1 / 2 = x - 1 / 2 - 1 by ring, show x - 1 + 1 / 2 = x - 1 / 2 by ring,
    show x + 1 - 1 / 2 = x + 1 / 2 by ring, show x + 1 + 1 / 2 = x + 1 / 2 + 1 by ring,
    show x - 1 / 2 + 1 = x + 1 / 2 by ring, show x + 1 / 2 - 1 = x - 1 / 2 by ring]
  simp only [left, right, s.A_at, s.B_at, Sextic.g, Sextic.up, Sextic.down, Sextic.d,
    edge, rho, ratioGap, bias, mixedConst, mixedLeft, mixedRight, scale, q]
  ring

end LGT.SU3Vertex.Excess

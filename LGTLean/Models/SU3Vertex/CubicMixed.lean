/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicStep

/-!
# A quadratic identity between adjacent cubic chains

The mixed commutator `S = HG - GR` has just two diagonals. Applying the
two cubics once more to `S` gives the companion `J` on the image of
the determinant map `G`. We compare all four bands simultaneously by
acting on a test function in the centred variable.

This calculation serves the stronger question in
`docs/conjectures/seventh_casimir.md` (motivation, arXiv:2407.19181v2,
lines 883–885).
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (t : ℝ)

/-- The three scalar coefficients of `HG, GR, G`. All parameters in
these coefficients belong to the longer of the two chains. -/
def mixedLeft : ℝ := s.q n - 2 * (s.constB n - s.constA n)

def mixedRight : ℝ := 2 * (s.constB n - s.constA n - s.q n)

def mixedConst : ℝ :=
  -(s.scale n t ^ 3) * ((t + 1) ^ 2 - 1) / 4 -
    s.scale n t ^ 2 * t * (s.linA n - s.linB n) / 2 +
    s.scale n t * t * (s.constA n + s.constB n) + (2 - s.scale n t) * (s.q n) ^ 2 / 4 -
    s.q n * (s.constB n - s.constA n)

set_option maxHeartbeats 2400000 in
-- Compare the coefficients of the test function at the four half-integers.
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

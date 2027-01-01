/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicStep

/-!
# A five-diagonal matrix with an alternating null row

For the companion `J` of the cubic `H` choose a quadratic polynomial in `H`
so that subtracting it from a positive multiple of `J` gives a matrix
annihilated on the left by the alternating row. The first off-diagonals
are positive and the second ones are negative. Conjugation by alternating
signs will then give a matrix with zero column sums and nonpositive
off-diagonal entries.

This calculation concerns the stronger question in
`docs/conjectures/seventh_casimir.md` (motivation, arXiv:2407.19181v2,
lines 883–885).
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

/-- After removal of the product of the three decreasing powers, a step
has this coefficient. Here `r,u,a` are the elementary symmetric functions
of the three increasing powers and `v,b` are the last two of the decreasing
powers. -/
def stepWeight (L t r u a v b : ℝ) : ℝ :=
  2 * (a - b) + (L * (L - 1) + 2) * r - (L - 1) * u + (L + 1) * v +
    t * (L ^ 2 + 1) + 2 * L * (L - 1) + 4

private theorem stepWeight_pos {L t x y z p q r : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hL : L = x + y + z + p + q + r + t + 2) :
    0 < stepWeight L t (x + y + z) (x * y + x * z + y * z) (x * y * z)
      (p * q + p * r + q * r) (p * q * r) := by
  have hl : 0 ≤ L - 1 := by linarith
  have hl' : 0 ≤ L := by linarith
  have h₁ : x * y + x * z + y * z ≤ L * (x + y + z) := by
    rw [hL]
    nlinarith
  have h₂ : 2 * (p * q * r) ≤ (L + 1) * (p * q + p * r + q * r) := by
    have e₁ := mul_le_mul_of_nonneg_right (show r ≤ L + 1 by linarith) (mul_nonneg hp hq)
    have e₂ := mul_le_mul_of_nonneg_right (show p ≤ L + 1 by linarith) (mul_nonneg hq hr)
    linarith only [e₁, e₂, show 0 ≤ (L + 1) * (p * r) by positivity]
  unfold stepWeight
  linarith only [mul_le_mul_of_nonneg_left h₁ hl, h₂, hx, hy, hz,
    show 0 ≤ x * y * z by positivity, show 0 ≤ t * (L ^ 2 + 1) by positivity,
    mul_nonneg hl' hl]

variable (s : Excess) (n : ℕ) (t : ℝ)

/-- The factor on the first lower diagonal in the centred variable. -/
def forwardWeight (x : ℝ) : ℝ :=
  stepWeight (s.scale n t) t (s.w n / 2 + 3 * x)
    (3 * x ^ 2 + s.w n * x + s.linA n) (s.A (x - s.origin n))
    (3 * x ^ 2 - s.w n * x - s.linB n) (s.B n (x - s.origin n))

/-- The factor on the first upper diagonal. -/
def backwardWeight (x : ℝ) : ℝ :=
  stepWeight (s.scale n t) t (s.w n / 2 - 3 * x)
    (3 * x ^ 2 - s.w n * x - s.linB n) (s.B n (x - s.origin n))
    (3 * x ^ 2 + s.w n * x + s.linA n) (s.A (x - s.origin n))

theorem weights_pos (ht : 0 ≤ t) {j : ℝ} (hj : 0 ≤ j) (hn : j ≤ n) :
    0 < s.forwardWeight n t (s.origin n + j) ∧
    0 < s.backwardWeight n t (s.origin n + j) := by
  have ep : 0 ≤ (n : ℝ) - j := sub_nonneg.mpr hn
  have ha := add_nonneg hj s.ha
  have hb := add_nonneg hj s.hb
  have hc := add_nonneg ep s.hc
  have hd := add_nonneg ep s.hd
  have e₁ := stepWeight_pos ht hj ha hb ep hc hd
    (L := s.scale n t) (by unfold scale w; ring)
  have e₂ := stepWeight_pos ht ep hc hd hj ha hb
    (L := s.scale n t) (by unfold scale w; ring)
  unfold forwardWeight backwardWeight
  simp only [add_sub_cancel_left, A, B]
  constructor
  · convert e₁ using 2 <;> simp only [linA, linB, origin, w] <;> ring
  · convert e₂ using 2 <;> simp only [linA, linB, origin, w] <;> ring

def multiplier : ℝ := s.scale n t * (s.scale n t - 1)

def linearShift : ℝ :=
  -s.scale n t * s.q n - 2 * (s.constB n - s.constA n)

def constantShift : ℝ :=
  (s.constB n - s.constA n) ^ 2 + (s.rho n t + s.multiplier n t *
    (s.ratioGap n t + 1) / 2) * (s.constA n + s.constB n) +
    s.linearShift n t * (s.constB n - s.constA n)

/-- Subtracting a polynomial in `H` preserves the off-diagonal part
in the eigenbasis of `H`, up to a common factor. -/
def bands : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  s.multiplier n t • s.J n t - s.H n t * s.H n t + s.linearShift n t • s.H n t +
    s.constantShift n t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

set_option maxHeartbeats 2400000 in
-- Collect the polynomials multiplying the test function at all five sites at once.
theorem bands_acts : Acts (grid n (s.origin n)) (grid n (s.origin n)) (s.bands n t)
    (fun z x ↦ s.A (x - s.origin n) * s.backwardWeight n t x * (z (x - 1) + z x) +
      s.B n (x - s.origin n) * s.forwardWeight n t x * (z (x + 1) + z x) -
      s.A (x - s.origin n) * s.A (x - 1 - s.origin n) * (z (x - 2) - z x) -
      s.B n (x - s.origin n) * s.B n (x + 1 - s.origin n) * (z (x + 2) - z x)) := by
  have h := s.H_acts n t
  refine (((((s.J_acts n t).smul (s.multiplier n t)).sub (h.mul h)).add
    (h.smul (s.linearShift n t))).add
    ((acts_one _).smul (s.constantShift n t))).congr ?_
  intro z x
  simp only [Sextic.act, Sextic.companion, sub_add_cancel, add_sub_cancel_right,
    show x - 1 - 1 = x - 2 by ring, show x + 1 + 1 = x + 2 by ring]
  simp only [backwardWeight, forwardWeight, stepWeight, left, right, s.A_at, s.B_at,
    Sextic.g, Sextic.up, Sextic.down, Sextic.d, edge, rho, ratioGap, bias, constantShift,
    linearShift, multiplier, scale, q]
  ring

end LGT.SU3Vertex.Excess

/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicStep

/-!
# A five-diagonal matrix with an alternating null row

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

With `L = w + t + 2` this file studies the matrix

  `M = L (L - 1) • J - H² + m • H + k • 1`   (`s.bands n t`),

with explicit scalars `m = s.linearShift n t`, `k = s.constantShift n t`. In the eigenbasis of `H`
its entries off the diagonal are those of `J` up to the factor `L (L - 1)`. In the naive basis it is
five-diagonal. At distance one from the diagonal its entries are `A(j) f⁻(p + j)` and
`B(j) f⁺(p + j)`, with weights `f⁺, f⁻` (`s.forwardWeight`, `s.backwardWeight`) that are positive
for `t ≥ 0`, and at distance two they are `-A(j) A(j - 1)` and `-B(j) B(j + 1)`. The diagonal is
such that the alternating row `((-1)^i)_i` annihilates `M` from the left. So after conjugation by
alternating signs the column sums vanish and, for `t ≥ 0`, all off-diagonal entries are nonpositive.
`CubicCuts.lean` uses this to show that no nonempty proper subset of the eigenvectors spans a
`J`-invariant subspace.

The formula is proved by comparing the coefficients of a test function at the five sites
`x - 2, …, x + 2`.

Motivation: the stronger question in `docs/conjectures/seventh_casimir.md`, arXiv:2407.19181v2,
lines 883–885.

## Main definitions

* `LGT.SU3Vertex.Excess.bands` — the matrix `M`.
* `LGT.SU3Vertex.Excess.stepWeight`, `LGT.SU3Vertex.Excess.forwardWeight`,
  `LGT.SU3Vertex.Excess.backwardWeight` — the positive factors at distance one.

## Main results

* `LGT.SU3Vertex.Excess.bands_acts` — the action of `M` as a five-term difference operator.
* `LGT.SU3Vertex.Excess.weights_pos` — the factors are positive at all sites, for `t ≥ 0`.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

/-- The factor of an entry at distance one from the diagonal of `M`. Here `r, u, a` are the
elementary symmetric functions of degrees one, two and three of the three increasing powers,
`v, b` are those of degrees two and three of the decreasing powers, and `L = w + t + 2`. -/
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

/-- The factor `f⁺` in the entry `B(j) f⁺` of `M` one row below the diagonal, at the centred
coordinate `x`. -/
def forwardWeight (x : ℝ) : ℝ :=
  stepWeight (s.scale n t) t (s.w n / 2 + 3 * x)
    (3 * x ^ 2 + s.w n * x + s.linA n) (s.A (x - s.origin n))
    (3 * x ^ 2 - s.w n * x - s.linB n) (s.B n (x - s.origin n))

/-- The factor `f⁻` in the entry `A(j) f⁻` of `M` one row above the diagonal, at the centred
coordinate `x`. -/
def backwardWeight (x : ℝ) : ℝ :=
  stepWeight (s.scale n t) t (s.w n / 2 - 3 * x)
    (3 * x ^ 2 - s.w n * x - s.linB n) (s.B n (x - s.origin n))
    (3 * x ^ 2 + s.w n * x + s.linA n) (s.A (x - s.origin n))

/-- For `t ≥ 0` both weights are positive at the coordinate `p + j`, for all real `0 ≤ j ≤ n`. -/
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

/-- The factor `L (L - 1)` of the companion `J` in `M`, with `L = w + t + 2`. -/
def multiplier : ℝ := s.scale n t * (s.scale n t - 1)

/-- The coefficient of `H` in the matrix `M`. -/
def linearShift : ℝ :=
  -s.scale n t * s.q n - 2 * (s.constB n - s.constA n)

/-- The coefficient of the identity in the matrix `M`. -/
def constantShift : ℝ :=
  (s.constB n - s.constA n) ^ 2 + (s.rho n t + s.multiplier n t *
    (s.ratioGap n t + 1) / 2) * (s.constA n + s.constB n) +
    s.linearShift n t * (s.constB n - s.constA n)

/-- The matrix `M = L (L - 1) • J - H² + m • H + k • 1`, a polynomial in the centred cubic matrix
`H` and its companion `J`. -/
def bands : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  s.multiplier n t • s.J n t - s.H n t * s.H n t + s.linearShift n t • s.H n t +
    s.constantShift n t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

set_option maxHeartbeats 2400000 in
-- Collect the polynomials multiplying the test function at all five sites at once.
/-- The transpose of `M` maps a function `z` of the centred coordinate `x = p + j` to the sum of
`A(j) f⁻ (z(x-1) + z(x)) + B(j) f⁺ (z(x+1) + z(x))` and
`-A(j) A(j-1) (z(x-2) - z(x)) - B(j) B(j+1) (z(x+2) - z(x))`, where `f⁺`, `f⁻` are the two weights
at `x`. In particular it annihilates functions with `z(x + 1) = -z(x)`. -/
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

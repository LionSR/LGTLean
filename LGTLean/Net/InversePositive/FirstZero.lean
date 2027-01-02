/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.LongComparison

/-!
# Two inequalities at a first zero of a solution

Let `x`, `y` be nonnegative solutions of two coupled five-diagonal equations `A x + √r y = 0`,
`B y + √r x = 0` on an initial interval, and suppose that `x` has its first zero at the site `j`.
Rows of the equations near `j`, and sums of the first rows, give five linear inequalities between
the two values of each solution before `j` and the value of `y` at `j`. They are the structure
`Contact`, whose coefficients `P, Q, K, R` come from the entries at distance one from the diagonal,
`d, D, E` from the diagonal, and `u, v, b` from the entries at distance two and from column sums.
This file contains only the algebra of these inequalities.

If the coefficients satisfy sign conditions and one further inequality (`Window`), a contact
implies lower bounds for the coupling `r`:

  `(P Q - Q v - E) d < r`,
  `a K b + (D + a R) (d - u (v + K / 2)) ≤ r`

for every `a > 0` with `a (P + R) ≤ P Q - D` and `2 E ≤ a K`. Thus there is no first zero at `j` if
`r` violates one of them.

## Main definitions

* `ManyBody.InversePositive.Window`, `ManyBody.InversePositive.Contact`.

## Main results

* `ManyBody.InversePositive.Window.first`, `ManyBody.InversePositive.Window.second`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {P Q K R d D E u v b r x y w z l : ℝ}

/-- Conditions on the coefficients near a site. In the application `P, Q, K` come from entries at
distance one from the diagonal and `d, D, E` are diagonal entries. -/
structure Window (P Q K R d D E u v b : ℝ) : Prop where
  /-- `P` is positive. -/
  p : 0 < P
  /-- `Q` is positive. -/
  q : 0 < Q
  /-- `K` is positive. -/
  k : 0 < K
  /-- `R` is nonnegative. -/
  hR : 0 ≤ R
  /-- `d` is nonnegative. -/
  hd : 0 ≤ d
  /-- `D` is nonnegative. -/
  hD : 0 ≤ D
  /-- `E` is nonnegative. -/
  hE : 0 ≤ E
  /-- `u` is nonnegative. -/
  hu : 0 ≤ u
  /-- `v` is nonnegative. -/
  hv : 0 ≤ v
  /-- `b` is nonnegative. -/
  hb : 0 ≤ b
  /-- The diagonal entry `d` is at least `u (K + v)`. -/
  room : 0 ≤ d - u * (K + v)
  /-- The coefficient `P` is at most `K`. -/
  drop : P ≤ K
  /-- The inequality `(P + R) E < K (P Q - D)`. -/
  gap : (P + R) * E < K * (P * Q - D)

/-- The inequalities satisfied at a first zero of one of the two solutions. Up to positive factors,
`x` and `l` are its two preceding values, and `w`, `y`, `z` are the values of the other solution at
the zero and at the two preceding sites. -/
structure Contact (P Q K R d D E u v b r x y w z l : ℝ) : Prop where
  /-- The coupling is positive. -/
  hr : 0 < r
  /-- The value before the zero is positive. -/
  hx : 0 < x
  /-- The value of the other solution before the zero is positive. -/
  hy : 0 < y
  /-- The value of the other solution two sites before the zero is positive. -/
  hz : 0 < z
  /-- The value two sites before the zero is nonnegative. -/
  hl : 0 ≤ l
  /-- The sum of the rows up to the site before the zero, combined with the row at the zero, in the
  equation for the solution with the zero. -/
  lower : P * (y + (d - u * (K + v)) * x + u * z) ≤ w
  /-- The row before the zero in the equation for the other solution. -/
  upper : Q * w ≤ D * y + r * x
  /-- The row two sites before the zero in the equation for the solution with the zero. -/
  prev : K * x ≤ E * l + z
  /-- The sum of the first rows up to two sites before the zero, for the solution with the zero. -/
  sum : z ≤ (K + v) * x
  /-- The sum of the first rows up to two sites before the zero, for the other solution. -/
  opposite : r * l + b * z ≤ R * y + w

namespace Window

/-- If the inequalities of a first zero hold, then `(P Q - Q v - E) d < r`. -/
theorem first (h : Window P Q K R d D E u v b)
    (g : Contact P Q K R d D E u v b r x y w z l) :
    (P * Q - Q * v - E) * d < r := by
  have hp : 0 < K * Q - E := by
    apply pos_of_mul_pos_left _ h.p.le
    linarith only [h.gap, mul_nonneg h.hR h.hE, mul_nonneg h.k.le h.hD]
  have hl : (K * Q - E) * w ≤ (K * D + E * R) * y + r * z := by
    linarith only [mul_le_mul_of_nonneg_left g.upper h.k.le,
      mul_le_mul_of_nonneg_left g.prev g.hr.le,
      mul_le_mul_of_nonneg_left g.opposite h.hE, mul_nonneg h.hE (mul_nonneg h.hb g.hz.le)]
  have hm : (K * Q - E) * P * ((d - u * (K + v)) * x + u * z) < r * z := by
    linarith only [hl, mul_le_mul_of_nonneg_left g.lower hp.le,
      mul_lt_mul_of_pos_right h.gap g.hy]
  have hn : (P * Q - Q * v - E) * (K + v) ≤ (K * Q - E) * P := by
    linarith only [mul_nonneg (add_nonneg (sub_nonneg.mpr h.drop) h.hv)
      (add_nonneg h.hE (mul_nonneg h.q.le h.hv))]
  have ht : d * z ≤ ((d - u * (K + v)) * x + u * z) * (K + v) := by
    linarith only [mul_le_mul_of_nonneg_left g.sum h.room]
  apply lt_of_mul_lt_mul_right _ (mul_pos g.hz (add_pos_of_pos_of_nonneg h.k h.hv)).le
  linarith only [mul_lt_mul_of_pos_right hm (add_pos_of_pos_of_nonneg h.k h.hv),
    mul_le_mul_of_nonneg_right hn (mul_nonneg h.hd g.hz.le),
    mul_le_mul_of_nonneg_left ht (mul_pos hp h.p).le]

private theorem second_aux (h : Window P Q K R d D E u v b)
    (g : Contact P Q K R d D E u v b r x y w z l) {a : ℝ} (ha : 0 < a)
    (h₁ : a * (P + R) ≤ P * Q - D) :
    a * (r * l + b * z) + (D + a * R) * ((d - u * (K + v)) * x + u * z) ≤ r * x := by
  have hw : 0 < w :=
    (mul_pos h.p (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg g.hy (mul_nonneg h.room g.hx.le))
      (mul_nonneg h.hu g.hz.le))).trans_le g.lower
  apply le_of_mul_le_mul_left _ h.p
  linarith only [mul_le_mul_of_nonneg_left g.upper h.p.le,
    mul_le_mul_of_nonneg_right h₁ hw.le, mul_le_mul_of_nonneg_left g.opposite (mul_pos h.p ha).le,
    mul_le_mul_of_nonneg_left g.lower (add_nonneg h.hD (mul_nonneg ha.le h.hR))]

/-- If the inequalities of a first zero hold, then `a K b + (D + a R) (d - u (v + K / 2)) ≤ r` for
every `a > 0` with `a (P + R) ≤ P Q - D` and `2 E ≤ a K`. -/
theorem second (h : Window P Q K R d D E u v b)
    (g : Contact P Q K R d D E u v b r x y w z l) {a : ℝ} (ha : 0 < a)
    (h₁ : a * (P + R) ≤ P * Q - D) (h₂ : 2 * E ≤ a * K) :
    a * K * b + (D + a * R) * (d - u * (v + K / 2)) ≤ r := by
  have aux := h.second_aux g ha h₁
  have hn := add_nonneg (mul_nonneg h.room g.hx.le) (mul_nonneg h.hu g.hz.le)
  have hp := add_nonneg h.hD (mul_nonneg ha.le h.hR)
  have hl : a * l ≤ x := by
    apply le_of_mul_le_mul_left _ g.hr
    linarith only [aux, mul_nonneg hp hn, mul_nonneg ha.le (mul_nonneg h.hb g.hz.le)]
  have hz : K / 2 * x ≤ z := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [mul_le_mul_of_nonneg_right h₂ g.hx.le,
      mul_le_mul_of_nonneg_left g.prev ha.le, mul_le_mul_of_nonneg_left hl h.hE]
  have hb : E * b < r := by
    by_contra! he
    have he' : K * r * x ≤ E * (r * l + b * z) := by
      linarith only [mul_le_mul_of_nonneg_left g.prev g.hr.le,
        mul_le_mul_of_nonneg_right he g.hz.le]
    have h₀ : 0 < a * K * (r * x) :=
      mul_pos (mul_pos ha h.k) (mul_pos g.hr g.hx)
    have hk : a * (r * l + b * z) ≤ r * x := by
      exact (le_add_of_nonneg_right (mul_nonneg hp hn)).trans aux
    linarith only [mul_le_mul_of_nonneg_left he' ha.le, mul_le_mul_of_nonneg_left hk h.hE,
      mul_le_mul_of_nonneg_right h₂ (mul_pos g.hr g.hx).le, h₀]
  have hd : b * (K * x) ≤ r * l + b * z := by
    linarith only [mul_le_mul_of_nonneg_left g.prev h.hb, mul_le_mul_of_nonneg_right hb.le g.hl]
  apply le_of_mul_le_mul_right _ g.hx
  linarith only [aux, mul_le_mul_of_nonneg_left hd ha.le,
    mul_le_mul_of_nonneg_left hz (mul_nonneg hp h.hu)]

end Window

end ManyBody.InversePositive

end

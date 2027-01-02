/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.LongComparison

/-!
# Two necessary conditions for a first zero

Consider two coupled band equations. Positive diagonal rescaling
makes every forward jump of length two have magnitude one.
At the first zero of one of the two solutions, five scalar
inequalities follow from individual rows and sums of rows.
They give *lower* bounds on the spectral parameter `r`.

The second bound uses the previous diagonal of the opposite
factor, through its residual `b`. This matters when the two
diagonals have different orders of growth.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {P Q K R d D E u v b r x y w z l : ℝ}

/-- Local coefficients around the site immediately before a first zero.
Here `P Q K` are nearest coefficients, `d D E` diagonal coefficients. -/
structure Window (P Q K R d D E u v b : ℝ) : Prop where
  p : 0 < P
  q : 0 < Q
  k : 0 < K
  hR : 0 ≤ R
  hd : 0 ≤ d
  hD : 0 ≤ D
  hE : 0 ≤ E
  hu : 0 ≤ u
  hv : 0 ≤ v
  hb : 0 ≤ b
  room : 0 ≤ d - u * (K + v)
  drop : P ≤ K
  gap : (P + R) * E < K * (P * Q - D)

/-- Scalar information from a first zero. `x,l` are the preceding two
entries and `w,y,z` are entries of the opposite solution multiplied by
the coupling. Boundary equations further away enter only via inequalities. -/
structure Contact (P Q K R d D E u v b r x y w z l : ℝ) : Prop where
  hr : 0 < r
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hl : 0 ≤ l
  lower : P * (y + (d - u * (K + v)) * x + u * z) ≤ w
  upper : Q * w ≤ D * y + r * x
  prev : K * x ≤ E * l + z
  sum : z ≤ (K + v) * x
  opposite : r * l + b * z ≤ R * y + w

namespace Window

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

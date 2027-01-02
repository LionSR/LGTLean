/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioCoefficients

/-!
# Comparison of two consecutive values of a fractional map

The ratios of a four-term recurrence satisfy `r = (p + u a) / (q + v c)`, where `a` and `c` are the
values at the neighbouring sites. Let `u, p` be the coefficients of the numerator at one site and
`U, P` those at the next. This file bounds the growth of the numerators and combines it with the
corresponding bound for the denominators.

Suppose `0 ≤ u`, `0 < U`, `0 < p < P`, `0 < q`, `u P ≤ U p` (`Growth u U p P q`), and let the
values `a ≥ b ≥ 0` at the two sites satisfy `p b ≤ 2 q` and `u a ≤ U b` (`Admissible u U p q a b`).
Then `p + u a < P + U b`. If for `0 < L < H` and a number `k` the polynomial inequality

  `4 (H + L) ((P - p) p + 2 (U - u) q) ≤ k (H - L) (p² + 2 u q)`

holds (`Slope u U p P q L H k`), then `P + U b ≤ (1 + k (H - L) / (4 (H + L))) (p + u a)`. A bound
with `k = 3` for one factor and with `k = 5` for the other give a total relative change smaller
than `H / L`.

## Main results

* `ManyBody.FourTerm.Growth.rise`, `ManyBody.FourTerm.Growth.limit`: lower and upper bound on the
  growth.
* `ManyBody.FourTerm.combine_slopes`: the combination of two such bounds.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

/-- Conditions on the coefficients `u, p` and `U, P` at two consecutive sites, with `q` the
coefficient in the other part of the fraction at the first site. -/
structure Growth (u U p P q : ℝ) : Prop where
  /-- The first coefficient of the neighbouring value is nonnegative. -/
  small : 0 ≤ u
  /-- The second coefficient of the neighbouring value is positive. -/
  pos : 0 < U
  /-- The first constant term is positive. -/
  start : 0 < p
  /-- The constant terms increase. -/
  increase : p < P
  /-- The coefficient `q` is positive. -/
  other : 0 < q
  /-- The ratio of the constant terms is at most that of the coefficients: `u P ≤ U p`. -/
  compare : u * P ≤ U * p

/-- Conditions on the neighbouring values `a`, `b` entering at two consecutive sites. -/
structure Admissible (u U p q a b : ℝ) : Prop where
  /-- The second value is nonnegative. -/
  pos : 0 ≤ b
  /-- The values decrease. -/
  order : b ≤ a
  /-- The second value is at most `2 q / p`. -/
  bound : p * b ≤ 2 * q
  /-- The products with the coefficients increase: `u a ≤ U b`. -/
  weighted : u * a ≤ U * b

/-- The inequality `4 (H + L) ((P - p) p + 2 (U - u) q) ≤ k (H - L) (p² + 2 u q)`, a sufficient
condition for the relative growth of `p + u a` to be at most `k (H - L) / (4 (H + L))`. -/
def Slope (u U p P q L H k : ℝ) : Prop :=
  4 * (H + L) * ((P - p) * p + 2 * (U - u) * q) ≤ k * (H - L) * (p * p + 2 * u * q)

variable {u U p P q a b L H k : ℝ}

theorem Admissible.zero (hq : 0 < q) : Admissible u U p q 0 0 :=
  ⟨le_rfl, le_rfl, by simpa using hq.le, by simp⟩

namespace Growth

variable (h : Growth u U p P q) (v : Admissible u U p q a b)

include h v

/-- The expression `p + u a` is positive and strictly increases from one site to the next. -/
theorem rise :
    0 < p + u * a ∧ p + u * a < P + U * b :=
  ⟨add_pos_of_pos_of_nonneg h.start (mul_nonneg h.small (v.pos.trans v.order)),
    add_lt_add_of_lt_of_le h.increase v.weighted⟩

/-- Under the polynomial condition `Slope`, the relative growth of `p + u a` is at most
`k (H - L) / (4 (H + L))`. -/
theorem limit (hL : 0 < L) (hH : L < H) (hc : Slope u U p P q L H k) :
    P + U * b ≤ (1 + k * ((H - L) / (H + L)) / 4) * (p + u * a) := by
  let m := p * p + 2 * u * q
  let t := P * p + 2 * U * q
  have hm : 0 < m := add_pos_of_pos_of_nonneg (mul_pos h.start h.start)
    (mul_nonneg (mul_nonneg (by norm_num) h.small) h.other.le)
  have ht : 0 < t := add_pos (mul_pos (h.start.trans h.increase) h.start)
    (mul_pos (mul_pos (by norm_num) h.pos) h.other)
  have hj := mul_nonneg (sub_nonneg.mpr v.bound) (sub_nonneg.mpr h.compare)
  have hs : t ≤ (1 + k * ((H - L) / (H + L)) / 4) * m := by
    have hden := add_pos (hL.trans hH) hL
    unfold Slope at hc
    dsimp only [m, t]
    field_simp
    linarith only [hc]
  apply le_of_mul_le_mul_right _ hm
  calc
    _ ≤ t * (p + u * b) := by dsimp only [m, t]; linarith only [hj]
    _ ≤ t * (p + u * a) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left v.order h.small) _) ht.le
    _ ≤ _ := by
      rw [mul_right_comm _ (p + u * a) m]
      exact mul_le_mul_of_nonneg_right hs (h.rise v).1.le

end Growth

/-- If `R / r ≤ 1 + 3 t / 4` and `S / s ≤ 1 + 5 t / 4`, where `t = (H - L) / (H + L)` and
`0 < L < H`, then `(R S) / (r s) < H / L`. -/
theorem combine_slopes {r R s S : ℝ} (hL : 0 < L) (hH : L < H)
    (hr : 0 < r) (hR : 0 < R) (hs : 0 < s) (hS : 0 < S)
    (ha : R ≤ (1 + 3 * ((H - L) / (H + L)) / 4) * r)
    (hb : S ≤ (1 + 5 * ((H - L) / (H + L)) / 4) * s) :
    L * (R / s) < H * (r / S) := by
  let z := (H - L) / (H + L)
  have hd := add_pos (hL.trans hH) hL
  have hz : 0 < z := div_pos (sub_pos.mpr hH) hd
  have he : (H + L) * z = H - L := mul_div_cancel₀ _ hd.ne'
  have hp : L * ((1 + 3 * z / 4) * (1 + 5 * z / 4)) < H := by
    have hl := mul_pos (add_pos (hL.trans hH) (div_pos hL (by norm_num : (0 : ℝ) < 16)))
      (mul_pos hz hz)
    linarith only [he, congrArg (· * z) he, hl]
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hs hS, mul_assoc, mul_assoc, mul_comm r]
  calc
    _ ≤ L * (((1 + 3 * z / 4) * r) * ((1 + 5 * z / 4) * s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb hS.le (hR.le.trans ha)) hL.le
    _ = L * ((1 + 3 * z / 4) * (1 + 5 * z / 4)) * (s * r) := by ring
    _ < _ := mul_lt_mul_of_pos_right hp (mul_pos hs hr)

end ManyBody.FourTerm

end

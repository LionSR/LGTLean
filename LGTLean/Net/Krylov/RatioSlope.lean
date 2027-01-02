/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioCoefficients

/-!
# A slope test for the four-term ratio map

The numerator grows and the denominator decreases. Two local
polynomial bounds control their combined effect. The weights
three and five split a relative increment between the two.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

/-- Conditions on the two rows in one orientation. -/
structure Growth (u U p P q : ℝ) : Prop where
  small : 0 ≤ u
  pos : 0 < U
  start : 0 < p
  increase : p < P
  other : 0 < q
  compare : u * P ≤ U * p

/-- The input to one side of a two-row comparison. -/
structure Admissible (u U p q a b : ℝ) : Prop where
  pos : 0 ≤ b
  order : b ≤ a
  bound : p * b ≤ 2 * q
  weighted : u * a ≤ U * b

/-- A polynomial sufficient condition. -/
def Slope (u U p P q L H k : ℝ) : Prop :=
  4 * (H + L) * ((P - p) * p + 2 * (U - u) * q) ≤ k * (H - L) * (p * p + 2 * u * q)

variable {u U p P q a b L H k : ℝ}

theorem Admissible.zero (hq : 0 < q) : Admissible u U p q 0 0 :=
  ⟨le_rfl, le_rfl, by simpa using hq.le, by simp⟩

namespace Growth

variable (h : Growth u U p P q) (v : Admissible u U p q a b)

include h v

theorem rise :
    0 < p + u * a ∧ p + u * a < P + U * b :=
  ⟨add_pos_of_pos_of_nonneg h.start (mul_nonneg h.small (v.pos.trans v.order)),
    add_lt_add_of_lt_of_le h.increase v.weighted⟩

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

/-- The two relative increments together still cost less than H/L. -/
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

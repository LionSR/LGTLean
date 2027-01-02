/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CasimirFactors

/-!
# Lower bounds for the nearest-neighbour coefficients

For three real numbers `r i`, the leg factors of a trivalent vertex, and nonnegative numbers `x i`,
`y i` of links in the two orientations on the edge opposite the leg `i`, the coefficient of the
removal of one circuit by the annihilation operator `T_B` of the vertex is

  `near r x y = r_0 r_1 r_2 + (positive terms)`
  `  - (x_0 - 1) (y_1 + 1) (y_2 + 1) - x_1 y_0 (y_2 + 1) - (x_2 + 1) y_0 y_1`.

The leg factors satisfy `r_i ≥ x_k + y_k + 1` for each `k ≠ i` (`Controls r x y`), since every boson
on the leg `i` belongs to one of the two edges at `i` or to an unpaired determinant. Under these
inequalities each of the three negative products is at most one of the positive ones, which gives

  `near r x y > r_0 r_1 r_2`, `x_0 x_1 x_2 < r_0 r_1 r_2`, `drift r x ≥ 0`,

where `drift r x = r_0 r_1 + r_1 r_2 + r_2 r_0 - ∑_i r_i (x_i - 1)` is the coefficient of the terms
proportional to the number of unpaired determinants.

## Main definitions

* `LGT.SU3Vertex.LoopChart.Controls`: the inequalities for the leg factors.

## Main results

* `LGT.SU3Vertex.LoopChart.Controls.lt_near`, `LGT.SU3Vertex.LoopChart.Controls.volume_lt`,
  `LGT.SU3Vertex.LoopChart.Controls.drift_nonneg`: the three bounds.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {x y r : Fin 3 → ℝ} {u : ℝ}

/-- Each leg factor is at least one plus the number of links, in both orientations, on either of the
two edges at the leg: `x k + y k + 1 ≤ r i` for `k ≠ i`. -/
structure Controls (r x y : Fin 3 → ℝ) : Prop where
  /-- The edge opposite the leg `1` ends at the leg `0`. -/
  a : x 1 + y 1 + 1 ≤ r 0
  /-- The edge opposite the leg `2` ends at the leg `0`. -/
  b : x 2 + y 2 + 1 ≤ r 0
  /-- The edge opposite the leg `2` ends at the leg `1`. -/
  c : x 2 + y 2 + 1 ≤ r 1
  /-- The edge opposite the leg `0` ends at the leg `1`. -/
  d : x 0 + y 0 + 1 ≤ r 1
  /-- The edge opposite the leg `0` ends at the leg `2`. -/
  e : x 0 + y 0 + 1 ≤ r 2
  /-- The edge opposite the leg `1` ends at the leg `2`. -/
  f : x 1 + y 1 + 1 ≤ r 2

/-- The leg factors `u + 1 + ∑_{k ≠ i} (x k + y k)` satisfy the inequalities, for nonnegative `x`,
`y`, `u`. -/
theorem controls_factors (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    Controls (factors x y u) x y := by
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hy0 : 0 ≤ y 0 := hy 0
  have hy1 : 0 ≤ y 1 := hy 1
  have hy2 : 0 ≤ y 2 := hy 2
  constructor <;> simp [factors] <;> linarith

/-- The leg factors are positive. -/
theorem Controls.pos (h : Controls r x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Fin 3) :
    0 < r i := by
  have aux (j : Fin 3) : 0 < x j + y j + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (hx j) (hy j)) one_pos
  fin_cases i
  · exact (aux 1).trans_le h.a
  · exact (aux 2).trans_le h.c
  · exact (aux 0).trans_le h.e

/-- The product of the link numbers of a circuit is less than the product of the leg factors. -/
theorem Controls.volume_lt (h : Controls r x y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    volume x < volume r := by
  have aux (j : Fin 3) : x j < x j + y j + 1 := by linarith [show 0 ≤ y j from hy j]
  rw [volume, volume, show r 0 * r 1 * r 2 = r 2 * r 0 * r 1 by ring]
  have step {a b c d : ℝ} (ha : a < c) (hb : b < d) (hn : 0 ≤ a) (hm : 0 ≤ b) :
      a * b < c * d :=
    (mul_le_mul_of_nonneg_left hb.le hn).trans_lt (mul_lt_mul_of_pos_right ha (hm.trans_lt hb))
  exact step
    (step ((aux 0).trans_le h.e)
      ((aux 1).trans_le h.a) (hx 0) (hx 1))
    ((aux 2).trans_le h.c) (mul_nonneg (hx 0) (hx 1)) (hx 2)

/-- The coefficient `r_0 r_1 + r_1 r_2 + r_2 r_0 - ∑_i r_i (x_i - 1)` is nonnegative. -/
theorem Controls.drift_nonneg (h : Controls r x y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ drift r x := by
  rw [drift, sub_nonneg]
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        (by linarith [h.d, show 0 ≤ y 0 from hy 0]) (h.pos hx hy 0).le
    · exact mul_le_mul_of_nonneg_left
        (by linarith [h.f, show 0 ≤ y 1 from hy 1]) (h.pos hx hy 1).le
  · exact mul_le_mul_of_nonneg_left
      (by linarith [h.b, show 0 ≤ y 2 from hy 2]) (h.pos hx hy 2).le

/-- The coefficient `near r x y` is greater than the product of the leg factors. -/
theorem Controls.lt_near (h : Controls r x y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    volume r < near r x y := by
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hy0 : 0 ≤ y 0 := hy 0
  have hy1 : 0 ≤ y 1 := hy 1
  have hy2 : 0 ≤ y 2 := hy 2
  have hr0 := h.pos hx hy 0
  have hr1 := h.pos hx hy 1
  have hr2 := h.pos hx hy 2
  have ha : (x 0 - 1) * (y 1 + 1) * (y 2 + 1) ≤ r 2 * r 0 * (y 1 + 1) := by
    calc
      _ ≤ x 0 * (y 1 + 1) * (y 2 + 1) := by gcongr; linarith
      _ = x 0 * (y 2 + 1) * (y 1 + 1) := by ring
      _ ≤ _ := by gcongr <;> linarith [h.e, h.b]
  have hb : x 1 * y 0 * (y 2 + 1) ≤ r 0 * r 1 * (y 2 + 1) := by
    gcongr <;> linarith [h.a, h.d]
  have hc : (x 2 + 1) * y 0 * y 1 ≤ r 1 * r 2 * (y 0 + 1) := by
    rw [mul_right_comm (x 2 + 1)]
    gcongr <;> linarith [h.c, h.f]
  unfold volume near
  linarith only [ha, hb, hc, mul_nonneg hr2.le hy0,
    mul_pos hr1 (by positivity : 0 < y 2 + 1), mul_pos hr2 (by positivity : 0 < y 1 + 1)]

end LGT.SU3Vertex.LoopChart

end

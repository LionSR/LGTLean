/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CasimirFactors

/-!
# Uniform signs of the nearest shifts

Each negative product in the formula for one circuit is absorbed
by a different positive product. The result is a lower bound by
the product of all three leg factors.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {x y r : Fin 3 → ℝ} {u : ℝ}

/-- Each factor controls either of the two sides through that vertex. -/
structure Controls (r x y : Fin 3 → ℝ) : Prop where
  a : x 1 + y 1 + 1 ≤ r 0
  b : x 2 + y 2 + 1 ≤ r 0
  c : x 2 + y 2 + 1 ≤ r 1
  d : x 0 + y 0 + 1 ≤ r 1
  e : x 0 + y 0 + 1 ≤ r 2
  f : x 1 + y 1 + 1 ≤ r 2

theorem controls_factors (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    Controls (factors x y u) x y := by
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hy0 : 0 ≤ y 0 := hy 0
  have hy1 : 0 ≤ y 1 := hy 1
  have hy2 : 0 ≤ y 2 := hy 2
  constructor <;> simp [factors] <;> linarith

theorem Controls.pos (h : Controls r x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Fin 3) :
    0 < r i := by
  have aux (j : Fin 3) : 0 < x j + y j + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (hx j) (hy j)) one_pos
  fin_cases i
  · exact (aux 1).trans_le h.a
  · exact (aux 2).trans_le h.c
  · exact (aux 0).trans_le h.e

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

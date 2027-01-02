/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CorrectionValues

/-!
# Cutting a complete loop

Adding a loop then removing one gives the product of the three raised
link numbers. Reversing the order gives the product of the original
numbers. Neither identity requires division.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {s : Bool} {x y : Fin 3 → ℂ} {F : PairPoly}

theorem cut_C (s : Bool) (z : ℂ) (F : PairPoly) :
    cut s 0 1 2 (C z * F) = C z * cut s 0 1 2 F := by
  simp [cut, Derivation.leibniz]

theorem shift_C (s : Bool) (z : ℂ) (F : PairPoly) :
    shift s (C z * F) = C z * shift s F := by
  rw [shift, shift, cut_C, mul_left_comm]

theorem boundaryDet_eq (s : Bool) : boundaryDet = loop s 0 1 2 + loop (!s) 0 1 2 := by
  cases s <;> simp [boundaryDet, loop, arrow] <;> ring

theorem cut_reverse (s : Bool) (F : PairPoly) :
    cut s 0 1 2 (loop (!s) 0 1 2 * F) = loop (!s) 0 1 2 * cut s 0 1 2 F := by
  cases s <;> simp [loop, arrow, cut, Derivation.leibniz]

theorem Powers.loop_cut (h : Powers s 0 1 2 x y F) :
    loop s 0 1 2 * cut s 0 1 2 F = C (volume x) * F := by
  have he : loop s 0 1 2 * cut s 0 1 2 F =
      number (arrow s 1 2) (number (arrow s 2 0) (number (arrow s 0 1) F)) := by
    cases s <;> simp [loop, arrow, cut, number, Derivation.leibniz] <;> ring
  obtain ⟨ha, hb, hc, -, -, -⟩ := h
  unfold Counts at ha hb hc
  rw [he, hc, number_C, hb, number_C, number_C, ha, volume, map_mul, map_mul]
  ring

theorem Powers.cut_loop (h : Powers s 0 1 2 x y F) :
    cut s 0 1 2 (loop s 0 1 2 * F) = C (volume (x + 1)) * F := by
  let N (m : Fin 3 × Fin 3) (G : PairPoly) := number m G + G
  have he : cut s 0 1 2 (loop s 0 1 2 * F) =
      N (arrow s 1 2) (N (arrow s 2 0) (N (arrow s 0 1) F)) := by
    cases s <;> simp [N, loop, arrow, cut, number, Derivation.leibniz] <;> ring
  obtain ⟨ha, hb, hc, -, -, -⟩ := h
  unfold Counts at ha hb hc
  rw [he]
  simp only [N, number_add, number_C, ha, hb, hc, volume, Pi.add_apply, Pi.one_apply,
    map_add, map_mul, map_one]
  ring

theorem Powers.boundary_descent (h : Powers s 0 1 2 x y F) (r : Fin 3 → ℂ) :
    boundaryDet * descent s r x y F =
      C (near r x y * volume x) * F +
      C (near r x y - volume (x - 1)) * shift s F - shift s (shift s F) := by
  have he := (h.after_cut (by decide) (by decide) (by decide)).loop_cut
  rw [descent, boundaryDet_eq s, shift, shift, cut_reverse, map_mul, map_sub]
  linear_combination C (near r x y) * h.loop_cut - loop (!s) 0 1 2 * he

theorem Powers.created_descent (h : Powers s 0 1 2 x y F) (r : Fin 3 → ℂ) :
    descent s r (x + 1) y (loop s 0 1 2 * F) +
    descent s r x (y + 1) (loop (!s) 0 1 2 * F) =
      C (near r (x + 1) y * volume (x + 1)) * F +
      C (near r x (y + 1) - volume (x + 1)) * shift s F - shift s (shift s F) := by
  rw [descent, h.cut_loop, cut_C, descent, cut_reverse, shift, shift, cut_reverse,
    map_mul, map_sub]
  ring

end LGT.SU3Vertex.LoopChart

end

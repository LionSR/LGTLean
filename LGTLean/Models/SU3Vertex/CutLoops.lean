/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CorrectionValues

/-!
# Removing a circuit after adding one

In the polynomial ring in nine variables `X_IJ`, `I, J : Fin 3`, the variable `X_IJ` stands for a
directed link `I → J` between two legs of a trivalent vertex. For an orientation `s`, `loop s i j k`
is the product of the three link variables of the circuit and `cut s i j k` the product of the three
corresponding derivatives. Here `i, j, k = 0, 1, 2`, and the orientation `false` is the circuit
`0 → 1 → 2 → 0`. The operator `shift s = loop (!s) * cut s` replaces a circuit of orientation `s` by
the reverse one.

The predicate `Powers s i j k x y F` says that `F` is an eigenvector, or zero, of the number
operators `X_m ∂_m` of the six directed links, with the eigenvalue `x l` on the link of orientation
`s` opposite the vertex `l` and `y l` on the reversed link. The orientation `false` is the circuit
`i → j → k → i`. The product of the three entries of `x` is written `V(x) = x 0 * x 1 * x 2`
(`volume x`). On such an eigenvector `F`

  `loop s * cut s F = V(x) F`, `cut s (loop s * F) = V(x + 1) F`.

These rules are applied to the operator
`descent s r x y = near r x y * cut s - loop (!s) * cut s * cut s`, the part of the annihilation
operator `T_B` that removes links of orientation `s`, before and after multiplication with
`boundaryDet = loop false + loop true`, the image of a determinant creation operator. The results
are combinations of `F`, `shift s F` and `shift s (shift s F)`, with coefficient `-1` of the last
one.

## Main results

* `LGT.SU3Vertex.LoopChart.Powers.loop_cut`, `LGT.SU3Vertex.LoopChart.Powers.cut_loop`: the two
  rules.
* `LGT.SU3Vertex.LoopChart.Powers.boundary_descent`: multiplication with `boundaryDet` after
  `descent`.
* `LGT.SU3Vertex.LoopChart.Powers.created_descent`: `descent` after multiplication with
  `boundaryDet`.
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

/-- The image of the determinant of species `b` in the six link variables is the sum of the products
along the two circuits. -/
theorem boundaryDet_eq (s : Bool) : boundaryDet = loop s 0 1 2 + loop (!s) 0 1 2 := by
  cases s <;> simp [boundaryDet, loop, arrow] <;> ring

/-- Removing a circuit commutes with multiplication by the reverse circuit. -/
theorem cut_reverse (s : Bool) (F : PairPoly) :
    cut s 0 1 2 (loop (!s) 0 1 2 * F) = loop (!s) 0 1 2 * cut s 0 1 2 F := by
  cases s <;> simp [loop, arrow, cut, Derivation.leibniz]

/-- Adding a circuit of orientation `s` after removing one multiplies `F` by the product
`x 0 * x 1 * x 2` of its link numbers. -/
theorem Powers.loop_cut (h : Powers s 0 1 2 x y F) :
    loop s 0 1 2 * cut s 0 1 2 F = C (volume x) * F := by
  have he : loop s 0 1 2 * cut s 0 1 2 F =
      number (arrow s 1 2) (number (arrow s 2 0) (number (arrow s 0 1) F)) := by
    cases s <;> simp [loop, arrow, cut, number, Derivation.leibniz] <;> ring
  obtain ⟨ha, hb, hc, -, -, -⟩ := h
  unfold Counts at ha hb hc
  rw [he, hc, number_C, hb, number_C, number_C, ha, volume, map_mul, map_mul]
  ring

/-- Removing a circuit of orientation `s` after adding one multiplies `F` by the product
`(x 0 + 1) (x 1 + 1) (x 2 + 1)`. -/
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

/-- The product of `boundaryDet` with `descent s r x y F`: the diagonal coefficient is
`near r x y * V(x)`, the coefficient of `shift s F` is `near r x y - V(x - 1)`, and that of
`shift s (shift s F)` is `-1`. -/
theorem Powers.boundary_descent (h : Powers s 0 1 2 x y F) (r : Fin 3 → ℂ) :
    boundaryDet * descent s r x y F =
      C (near r x y * volume x) * F +
      C (near r x y - volume (x - 1)) * shift s F - shift s (shift s F) := by
  have he := (h.after_cut (by decide) (by decide) (by decide)).loop_cut
  rw [descent, boundaryDet_eq s, shift, shift, cut_reverse, map_mul, map_sub]
  linear_combination C (near r x y) * h.loop_cut - loop (!s) 0 1 2 * he

/-- The part `descent s` of the annihilation operator applied to the two terms of `boundaryDet * F`,
each with its own link numbers: the diagonal coefficient is `near r (x + 1) y * V(x + 1)`, the
coefficient of `shift s F` is `near r x (y + 1) - V(x + 1)`, and that of `shift s (shift s F)` is
`-1`. -/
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
